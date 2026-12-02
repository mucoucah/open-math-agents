import OMAStatements.S_mo_96576

-- Problem: mo-96576 (https://mathoverflow.net/questions/96576)
-- Credit: @mucoucah; first counterexample found by computation: {status: COUNTEREXAMPLE, n: 7, detail: f(7,m) for m=0..21: [0, 1, 2, 3, 3, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 3, 2, 2, 2, 2, 1, 1] is not unimodal}

/-!
# The sequence `m ↦ f 7 m` is not unimodal

Three facts about graphs on 7 vertices refute the statement at `n = 7`:

* `3 ≤ f 7 3`: the star `K_{1,3}` and the matching `3 K_2` are not 2-equidecomposable
  (a piece of the matching has maximum degree 1, but one of the two pieces of the star has
  degree at least 2 at the centre).
* `f 7 14 ≤ 2`: any two graphs with 14 edges are 2-equidecomposable. The complement of such a
  graph has 7 edges; the graphs with at most 7 edges are classified up to isomorphism by
  induction on the number of edges (65 classes with 7 edges), every step being a table of
  explicit relabellings, and each of the 2080 pairs of classes comes with an explicit
  certificate (a subgraph and two permutations).
* `3 ≤ f 7 15`: `K_6 + K_1` and `K_1 ∨ K_{3,3}` are not 2-equidecomposable. If `K_6 = A_0 ⊔ A_1`
  then the degrees satisfy `d_1 = 5 - d_0`, which gives a linear relation between the first two
  moments of the degree sequences of the pieces; transported to `K_1 ∨ K_{3,3}` it forces the
  sum of the degrees of one piece to be odd.

A peak `k ≥ 14` contradicts `f 7 3 ≤ f 7 14`, a peak `k ≤ 14` contradicts `f 7 15 ≤ f 7 14`.
All table checks are evaluated by the kernel (`decide +kernel`).
-/

namespace Mo96576

open OMA.S_mo_96576

/-! ### Pointwise form of `Equidecomp` -/

theorem disj_iff {V : Type} (A B : SimpleGraph V) :
    Disjoint A B ↔ ∀ a b, A.Adj a b → B.Adj a b → False := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h a b ha hb
    exact h (show (A ⊓ B).Adj a b from ⟨ha, hb⟩)
  · intro h a b hab
    exact (h a b hab.1 hab.2).elim

theorem equidecomp_mk {n r : ℕ} {G H : SimpleGraph (Fin n)} (A B : Fin r → SimpleGraph (Fin n))
    (hA : ∀ a b, G.Adj a b ↔ ∃ i, (A i).Adj a b)
    (hB : ∀ a b, H.Adj a b ↔ ∃ i, (B i).Adj a b)
    (dA : ∀ i j, i ≠ j → ∀ a b, (A i).Adj a b → (A j).Adj a b → False)
    (dB : ∀ i j, i ≠ j → ∀ a b, (B i).Adj a b → (B j).Adj a b → False)
    (hI : ∀ i, Nonempty (A i ≃g B i)) : Equidecomp r G H := by
  refine ⟨A, B, ?_, ?_, ?_, ?_, hI⟩
  · ext a b; rw [SimpleGraph.iSup_adj]; exact (hA a b).symm
  · ext a b; rw [SimpleGraph.iSup_adj]; exact (hB a b).symm
  · intro i j hij; exact (disj_iff _ _).2 (dA i j hij)
  · intro i j hij; exact (disj_iff _ _).2 (dB i j hij)

theorem equidecomp_elim {n r : ℕ} {G H : SimpleGraph (Fin n)} (h : Equidecomp r G H) :
    ∃ A B : Fin r → SimpleGraph (Fin n),
      (∀ a b, G.Adj a b ↔ ∃ i, (A i).Adj a b) ∧ (∀ a b, H.Adj a b ↔ ∃ i, (B i).Adj a b) ∧
      (∀ i j, i ≠ j → ∀ a b, (A i).Adj a b → (A j).Adj a b → False) ∧
      (∀ i j, i ≠ j → ∀ a b, (B i).Adj a b → (B j).Adj a b → False) ∧
      ∀ i, Nonempty (A i ≃g B i) := by
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := h
  refine ⟨A, B, ?_, ?_, ?_, ?_, hI⟩
  · intro a b; rw [← hA, SimpleGraph.iSup_adj]
  · intro a b; rw [← hB, SimpleGraph.iSup_adj]
  · intro i j hij; exact (disj_iff _ _).1 (dA hij)
  · intro i j hij; exact (disj_iff _ _).1 (dB hij)

theorem equidecomp_symm {n r : ℕ} {G H : SimpleGraph (Fin n)} (h : Equidecomp r G H) :
    Equidecomp r H G := by
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := h
  exact ⟨B, A, hB, hA, dB, dA, fun i => (hI i).map SimpleGraph.Iso.symm⟩

/-- An empty piece may be added, so `Equidecomp` is monotone in the number of pieces. -/
theorem equidecomp_succ {n r : ℕ} {G H : SimpleGraph (Fin n)} (h : Equidecomp r G H) :
    Equidecomp (r + 1) G H := by
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := equidecomp_elim h
  refine equidecomp_mk (Fin.cases ⊥ A) (Fin.cases ⊥ B) ?_ ?_ ?_ ?_ ?_
  · intro a b; rw [hA, Fin.exists_fin_succ]; simp
  · intro a b; rw [hB, Fin.exists_fin_succ]; simp
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _ a b h; simp at h
    · intro _ a b _ h; simp at h
    · intro hij a b; simp only [Fin.cases_succ]
      exact dA i j (fun h => hij (by rw [h])) a b
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _ a b h; simp at h
    · intro _ a b _ h; simp at h
    · intro hij a b; simp only [Fin.cases_succ]
      exact dB i j (fun h => hij (by rw [h])) a b
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cases_zero]; exact ⟨SimpleGraph.Iso.refl⟩
    · simp only [Fin.cases_succ]; exact hI i

theorem equidecomp_mono {n r r' : ℕ} {G H : SimpleGraph (Fin n)} (hr : r ≤ r')
    (h : Equidecomp r G H) : Equidecomp r' G H := by
  induction hr with
  | refl => exact h
  | step _ ih => exact equidecomp_succ ih

theorem equidecomp_zero_bot {n : ℕ} : Equidecomp 0 (⊥ : SimpleGraph (Fin n)) ⊥ := by
  refine equidecomp_mk (fun i => i.elim0) (fun i => i.elim0) ?_ ?_ ?_ ?_ ?_
  · intro a b; simp
  · intro a b; simp
  · intro i; exact i.elim0
  · intro i; exact i.elim0
  · intro i; exact i.elim0

theorem equidecomp_two_self {n : ℕ} (G : SimpleGraph (Fin n)) : Equidecomp 2 G G := by
  refine equidecomp_mk ![G, ⊥] ![G, ⊥] ?_ ?_ ?_ ?_ ?_
  · intro a b; rw [Fin.exists_fin_two]; simp
  · intro a b; rw [Fin.exists_fin_two]; simp
  · intro i j hij a b
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i j hij a b
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; exact ⟨SimpleGraph.Iso.refl⟩

/-- Transport along relabellings of both graphs. -/
theorem equidecomp_transport {n r : ℕ} {G H G' H' : SimpleGraph (Fin n)}
    (h : Equidecomp r G' H')
    (θ : Fin n ≃ Fin n) (hθ : ∀ x y, G.Adj (θ x) (θ y) ↔ G'.Adj x y)
    (η : Fin n ≃ Fin n) (hη : ∀ x y, H.Adj (η x) (η y) ↔ H'.Adj x y) : Equidecomp r G H := by
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := equidecomp_elim h
  refine equidecomp_mk (fun i => SimpleGraph.comap (⇑θ.symm) (A i))
    (fun i => SimpleGraph.comap (⇑η.symm) (B i)) ?_ ?_ ?_ ?_ ?_
  · intro a b
    have := hθ (θ.symm a) (θ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, hA]; rfl
  · intro a b
    have := hη (η.symm a) (η.symm b)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, hB]; rfl
  · intro i j hij a b h1 h2
    exact dA i j hij _ _ h1 h2
  · intro i j hij a b h1 h2
    exact dB i j hij _ _ h1 h2
  · intro i
    obtain ⟨e⟩ := hI i
    exact ⟨(SimpleGraph.Iso.comap θ.symm (A i)).trans
      (e.trans (SimpleGraph.Iso.comap η.symm (B i)).symm)⟩

/-! ### Removing one edge -/

theorem del_edge {V : Type} [Finite V] (G : SimpleGraph V) {m : ℕ} (hG : G.edgeSet.ncard = m + 1) :
    ∃ u v, G.Adj u v ∧ ∃ G' : SimpleGraph V, G'.edgeSet.ncard = m ∧
      ∀ a b, G'.Adj a b ↔ G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    refine ⟨u, v, (G.mem_edgeSet).1 he, G.deleteEdges {s(u, v)}, ?_, ?_⟩
    · rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hG]; rfl
    · intro a b
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

/-- Two graphs on `Fin n` with equally many edges are `r`-equidecomposable for some `r`
(split both into single edges), so the infimum defining `eps` is attained. -/
theorem exists_equidecomp {n : ℕ} : ∀ (m : ℕ) (G H : SimpleGraph (Fin n)),
    G.edgeSet.ncard = m → H.edgeSet.ncard = m → ∃ r, Equidecomp r G H := by
  intro m
  induction m with
  | zero =>
    intro G H hG hH
    rw [Set.ncard_eq_zero, SimpleGraph.edgeSet_eq_empty] at hG hH
    subst hG hH
    exact ⟨0, equidecomp_zero_bot⟩
  | succ m ih =>
    intro G H hG hH
    obtain ⟨u, v, huv, G', hG', hGadj⟩ := del_edge G hG
    obtain ⟨u', v', huv', H', hH', hHadj⟩ := del_edge H hH
    obtain ⟨r, hr⟩ := ih G' H' hG' hH'
    obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := equidecomp_elim hr
    have hne : u ≠ v := G.ne_of_adj huv
    have hne' : u' ≠ v' := H.ne_of_adj huv'
    -- a permutation sending u to u' and v to v'
    let π : Fin n ≃ Fin n := (Equiv.swap u u').trans (Equiv.swap (Equiv.swap u u' v) v')
    have hπu : π u = u' := by
      show Equiv.swap (Equiv.swap u u' v) v' (Equiv.swap u u' u) = u'
      rw [Equiv.swap_apply_left]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h
        have : Equiv.swap u u' u' = Equiv.swap u u' (Equiv.swap u u' v) := by rw [← h]
        rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
        exact hne this
      · exact hne'
    have hπv : π v = v' := by
      show Equiv.swap (Equiv.swap u u' v) v' (Equiv.swap u u' v) = v'
      rw [Equiv.swap_apply_left]
    refine ⟨r + 1, equidecomp_mk (Fin.cases (SimpleGraph.edge u v) A)
      (Fin.cases (SimpleGraph.edge u' v') B) ?_ ?_ ?_ ?_ ?_⟩
    · intro a b
      rw [Fin.exists_fin_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ← hA, hGadj, SimpleGraph.edge_adj]
      constructor
      · intro h
        by_cases hc : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        · exact Or.inl ⟨hc, G.ne_of_adj h⟩
        · exact Or.inr ⟨h, hc⟩
      · rintro (⟨h1 | h1, -⟩ | h)
        · rw [h1.1, h1.2]; exact huv
        · rw [h1.1, h1.2]; exact huv.symm
        · exact h.1
    · intro a b
      rw [Fin.exists_fin_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, ← hB, hHadj, SimpleGraph.edge_adj]
      constructor
      · intro h
        by_cases hc : (a = u' ∧ b = v') ∨ (a = v' ∧ b = u')
        · exact Or.inl ⟨hc, H.ne_of_adj h⟩
        · exact Or.inr ⟨h, hc⟩
      · rintro (⟨h1 | h1, -⟩ | h)
        · rw [h1.1, h1.2]; exact huv'
        · rw [h1.1, h1.2]; exact huv'.symm
        · exact h.1
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _ a b h1 h2
        simp only [Fin.cases_zero, Fin.cases_succ, SimpleGraph.edge_adj] at h1 h2
        exact ((hGadj a b).1 ((hA a b).2 ⟨j, h2⟩)).2 h1.1
      · intro _ a b h2 h1
        simp only [Fin.cases_zero, Fin.cases_succ, SimpleGraph.edge_adj] at h1 h2
        exact ((hGadj a b).1 ((hA a b).2 ⟨i, h2⟩)).2 h1.1
      · intro hij a b; simp only [Fin.cases_succ]
        exact dA i j (fun h => hij (by rw [h])) a b
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _ a b h1 h2
        simp only [Fin.cases_zero, Fin.cases_succ, SimpleGraph.edge_adj] at h1 h2
        exact ((hHadj a b).1 ((hB a b).2 ⟨j, h2⟩)).2 h1.1
      · intro _ a b h2 h1
        simp only [Fin.cases_zero, Fin.cases_succ, SimpleGraph.edge_adj] at h1 h2
        exact ((hHadj a b).1 ((hB a b).2 ⟨i, h2⟩)).2 h1.1
      · intro hij a b; simp only [Fin.cases_succ]
        exact dB i j (fun h => hij (by rw [h])) a b
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cases_zero]
        refine ⟨⟨π, ?_⟩⟩
        intro a b
        simp only [SimpleGraph.edge_adj]
        have e1 : ∀ c, π c = u' ↔ c = u := fun c => by rw [← hπu]; exact π.apply_eq_iff_eq
        have e2 : ∀ c, π c = v' ↔ c = v := fun c => by rw [← hπv]; exact π.apply_eq_iff_eq
        rw [e1, e2, e1, e2, π.injective.ne_iff]
      · simp only [Fin.cases_succ]; exact hI i

/-! ### Graphs on `Fin 7` as 21-bit masks -/

/-- Index of the unordered pair `{a, b}` (for `a ≠ b`) among the 21 pairs. -/
def eidx (a b : Fin 7) : ℕ :=
  if a.val < b.val then b.val * (b.val - 1) / 2 + a.val else a.val * (a.val - 1) / 2 + b.val

/-- Adjacency in the graph with mask `m`. -/
def adjB (m : ℕ) (a b : Fin 7) : Bool := (a != b) && m.testBit (eidx a b)

theorem eidx_comm : ∀ a b : Fin 7, eidx a b = eidx b a := by decide

theorem eidx_lt : ∀ a b : Fin 7, a ≠ b → eidx a b < 21 := by decide

theorem adjB_comm (m : ℕ) (a b : Fin 7) : adjB m a b = adjB m b a := by
  unfold adjB
  rw [eidx_comm a b, bne_comm]

theorem adjB_self (m : ℕ) (a : Fin 7) : adjB m a a = false := by simp [adjB]

theorem adjB_zero (a b : Fin 7) : adjB 0 a b = false := by simp [adjB]

/-- The graph with mask `m`. -/
def toSG (m : ℕ) : SimpleGraph (Fin 7) where
  Adj a b := adjB m a b = true
  symm := ⟨fun a b h => by rw [adjB_comm]; exact h⟩
  loopless := ⟨fun a h => by rw [adjB_self] at h; exact Bool.false_ne_true h⟩

/-- `G` is a relabelled copy of the mask graph `r`. -/
def Rep (r : ℕ) (G : SimpleGraph (Fin 7)) : Prop :=
  ∃ θ : Fin 7 ≃ Fin 7, ∀ x y, G.Adj (θ x) (θ y) ↔ adjB r x y = true

/-! ### Boolean checkers -/

def all7 (p : Fin 7 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6

theorem all7_iff (p : Fin 7 → Bool) : all7 p = true ↔ ∀ a, p a = true := by
  unfold all7
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ a
    fin_cases a <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩

/-- A check over the 21 pairs `x < y`. -/
def all21 (p : Fin 7 → Fin 7 → Bool) : Bool :=
  all7 fun x => all7 fun y => !(decide (x < y)) || p x y

theorem all21_iff (p : Fin 7 → Fin 7 → Bool) :
    all21 p = true ↔ ∀ x y, x < y → p x y = true := by
  unfold all21
  rw [all7_iff]
  constructor
  · intro h x y hxy
    have h1 := (all7_iff _).1 (h x) y
    simpa [hxy] using h1
  · intro h x
    rw [all7_iff]
    intro y
    by_cases hxy : x < y
    · simp [h x y hxy]
    · simp [hxy]

/-- A map `Fin 7 → Fin 7` from its base-8 digits. -/
def permOf (c : ℕ) (x : Fin 7) : Fin 7 := Fin.ofNat 7 (c / 8 ^ x.val % 8)

def injB (ρ : Fin 7 → Fin 7) : Bool := all21 fun x y => ρ x != ρ y

theorem injB_sound {ρ : Fin 7 → Fin 7} (h : injB ρ = true) : Function.Injective ρ := by
  have h1 := (all21_iff _).1 h
  intro x y hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h2 := h1 x y hlt
    rw [bne_iff_ne] at h2
    exact h2 hxy
  · have h2 := h1 y x hlt
    rw [bne_iff_ne] at h2
    exact h2 hxy.symm

/-- The equivalence given by an injective self-map of `Fin 7`. -/
noncomputable def eqv (ρ : Fin 7 → Fin 7) (h : Function.Injective ρ) : Fin 7 ≃ Fin 7 :=
  Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 h)

/-- `r'` relabelled by `ρ` is `r` plus the edge `ab`. -/
def stepB (r r' : ℕ) (ρ : Fin 7 → Fin 7) (a b : Fin 7) : Bool :=
  all21 fun x y =>
    adjB r' x y == (adjB r (ρ x) (ρ y) || (ρ x == a && ρ y == b) || (ρ x == b && ρ y == a))

/-- Row of a step table: for every non-edge `ab` of `r` an entry `r' + 2^21 * ρ` with `r'` in the
next list and `ρ` a relabelling of `r'` onto `r + ab`. -/
def rowB (L' : List ℕ) (r : ℕ) (row : List ℕ) : Bool :=
  all21 fun a b =>
    adjB r a b ||
      (L'.contains (row.getD (eidx a b) 0 % 2097152) &&
        injB (permOf (row.getD (eidx a b) 0 / 2097152)) &&
        stepB r (row.getD (eidx a b) 0 % 2097152) (permOf (row.getD (eidx a b) 0 / 2097152)) a b)

def levelB (L' : List ℕ) (T : List (ℕ × List ℕ)) : Bool := T.all fun e => rowB L' e.1 e.2

theorem stepB_sound {r r' : ℕ} {ρ : Fin 7 → Fin 7} {a b : Fin 7} (h : stepB r r' ρ a b = true)
    (hab : a ≠ b) (x y : Fin 7) :
    adjB r' x y = true ↔ (adjB r (ρ x) (ρ y) = true ∨ (ρ x = a ∧ ρ y = b) ∨ (ρ x = b ∧ ρ y = a)) := by
  have key : ∀ x y, x < y → (adjB r' x y = true ↔
      (adjB r (ρ x) (ρ y) = true ∨ (ρ x = a ∧ ρ y = b) ∨ (ρ x = b ∧ ρ y = a))) := by
    intro x y hxy
    have h1 := (all21_iff _).1 h x y hxy
    rw [beq_iff_eq] at h1
    rw [h1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact key x y hlt
  · subst heq
    rw [adjB_self, adjB_self]
    constructor
    · intro h0; exact absurd h0 Bool.false_ne_true
    · rintro (h0 | h0 | h0)
      · exact absurd h0 Bool.false_ne_true
      · exact absurd (h0.1.symm.trans h0.2) hab
      · exact absurd (h0.2.symm.trans h0.1) hab
  · rw [adjB_comm r' x y, adjB_comm r (ρ x) (ρ y), key y x hgt]
    constructor
    · rintro (h0 | h0 | h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h0.2, h0.1⟩)
      · exact Or.inr (Or.inl ⟨h0.2, h0.1⟩)
    · rintro (h0 | h0 | h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr ⟨h0.2, h0.1⟩)
      · exact Or.inr (Or.inl ⟨h0.2, h0.1⟩)

theorem rowB_sound_lt {L' : List ℕ} {r : ℕ} {row : List ℕ} (h : rowB L' r row = true)
    (a b : Fin 7) (hab : a < b) (hr : adjB r a b = false) :
    ∃ r' ∈ L', ∃ ρ : Fin 7 → Fin 7, Function.Injective ρ ∧ ∀ x y, adjB r' x y = true ↔
      (adjB r (ρ x) (ρ y) = true ∨ (ρ x = a ∧ ρ y = b) ∨ (ρ x = b ∧ ρ y = a)) := by
  have h1 := (all21_iff _).1 h a b hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, hr, false_or, Bool.false_eq_true,
    List.contains_iff_mem] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  exact ⟨_, h2, _, injB_sound h3, stepB_sound h4 (ne_of_lt hab)⟩

theorem rowB_sound {L' : List ℕ} {r : ℕ} {row : List ℕ} (h : rowB L' r row = true)
    (a b : Fin 7) (hab : a ≠ b) (hr : adjB r a b = false) :
    ∃ r' ∈ L', ∃ ρ : Fin 7 → Fin 7, Function.Injective ρ ∧ ∀ x y, adjB r' x y = true ↔
      (adjB r (ρ x) (ρ y) = true ∨ (ρ x = a ∧ ρ y = b) ∨ (ρ x = b ∧ ρ y = a)) := by
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact rowB_sound_lt h a b hlt hr
  · rw [adjB_comm] at hr
    obtain ⟨r', hr', ρ, hρ, hiff⟩ := rowB_sound_lt h b a hlt hr
    refine ⟨r', hr', ρ, hρ, fun x y => ?_⟩
    rw [hiff x y]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)
    · rintro (h1 | h1 | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)

/-- One level of the classification: graphs with `m + 1` edges from graphs with `m` edges. -/
theorem level_step {L' : List ℕ} {T : List (ℕ × List ℕ)} (hT : levelB L' T = true) {m : ℕ}
    (ih : ∀ G : SimpleGraph (Fin 7), G.edgeSet.ncard = m → ∃ r ∈ T.map Prod.fst, Rep r G)
    (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = m + 1) : ∃ r ∈ L', Rep r G := by
  obtain ⟨u, v, huv, G', hG', hadj⟩ := del_edge G hG
  obtain ⟨r, hr, θ, hθ⟩ := ih G' hG'
  obtain ⟨⟨r0, row⟩, hmem, rfl⟩ := List.mem_map.1 hr
  have hrow : rowB L' r0 row = true := by
    unfold levelB at hT
    rw [List.all_eq_true] at hT
    exact hT (r0, row) hmem
  have hne : u ≠ v := G.ne_of_adj huv
  have hab : θ.symm u ≠ θ.symm v := fun e => hne (θ.symm.injective e)
  have hnot : adjB r0 (θ.symm u) (θ.symm v) = false := by
    rw [Bool.eq_false_iff]
    intro hc
    have := (hθ (θ.symm u) (θ.symm v)).2 hc
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hadj] at this
    exact this.2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨r', hr', ρ, hρ, hiff⟩ := rowB_sound hrow _ _ hab hnot
  refine ⟨r', hr', (eqv ρ hρ).trans θ, fun x y => ?_⟩
  have e0 : ∀ c, ((eqv ρ hρ).trans θ) c = θ (ρ c) := fun c => rfl
  rw [e0, e0, hiff x y, ← hθ (ρ x) (ρ y), hadj]
  have e1 : ∀ c, c = θ.symm u ↔ θ c = u := fun c => by
    rw [Equiv.eq_symm_apply]
  have e2 : ∀ c, c = θ.symm v ↔ θ c = v := fun c => by
    rw [Equiv.eq_symm_apply]
  rw [e1, e2, e1, e2]
  constructor
  · intro h
    by_cases hc : (θ (ρ x) = u ∧ θ (ρ y) = v) ∨ (θ (ρ x) = v ∧ θ (ρ y) = u)
    · exact Or.inr hc
    · exact Or.inl ⟨h, hc⟩
  · rintro (h | h | h)
    · exact h.1
    · rw [h.1, h.2]; exact huv
    · rw [h.1, h.2]; exact huv.symm

/-! ### Complements -/

/-- Mask of the complement graph. -/
def cm (r : ℕ) : ℕ := 2097151 ^^^ r

theorem adjB_cm (r : ℕ) (x y : Fin 7) : adjB (cm r) x y = ((x != y) && !adjB r x y) := by
  unfold adjB cm
  rw [Nat.testBit_xor, show (2097151 : ℕ) = 2 ^ 21 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
  by_cases hxy : x = y
  · subst hxy; simp
  · have h1 : eidx x y < 21 := eidx_lt x y hxy
    have hb : (x != y) = true := by simpa using hxy
    simp [hb, h1]

theorem rep_compl {r : ℕ} {G : SimpleGraph (Fin 7)} (h : Rep r Gᶜ) : Rep (cm r) G := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, fun x y => ?_⟩
  rw [adjB_cm]
  have h1 := hθ x y
  rw [SimpleGraph.compl_adj] at h1
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : θ x ≠ θ y := fun e => hxy (θ.injective e)
    simp only [hxy, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', true_and]
    rw [← Bool.not_eq_true, ← h1]
    simp [hne]

theorem ncard_top : (⊤ : SimpleGraph (Fin 7)).edgeSet.ncard = 21 := by
  rw [Set.ncard_eq_toFinset_card']
  exact SimpleGraph.card_edgeFinset_top_eq_card_choose_two

theorem ncard_compl (G : SimpleGraph (Fin 7)) : G.edgeSet.ncard + Gᶜ.edgeSet.ncard = 21 := by
  rw [← Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.2 disjoint_compl_right),
    ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
  exact ncard_top

/-! ### Certificates for pairs -/

def isoB (s t : ℕ) (σ : Fin 7 → Fin 7) : Bool :=
  all21 fun x y => adjB t (σ x) (σ y) == adjB s x y

theorem isoB_adj {s t : ℕ} {σ : Fin 7 → Fin 7} (h : isoB s t σ = true) (x y : Fin 7) :
    adjB t (σ x) (σ y) = adjB s x y := by
  have key : ∀ x y, x < y → adjB t (σ x) (σ y) = adjB s x y := by
    intro x y hxy
    have h1 := (all21_iff _).1 h x y hxy
    rwa [beq_iff_eq] at h1
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact key x y hlt
  · subst heq; rw [adjB_self, adjB_self]
  · rw [adjB_comm t, adjB_comm s]; exact key y x hgt

theorem isoB_sound {s t : ℕ} {σ : Fin 7 → Fin 7} (h : isoB s t σ = true) (hσ : Function.Injective σ) :
    Nonempty (toSG s ≃g toSG t) := by
  refine ⟨⟨eqv σ hσ, ?_⟩⟩
  intro x y
  show adjB t (σ x) (σ y) = true ↔ adjB s x y = true
  rw [isoB_adj h]

/-- A packed certificate `c = s + 2^21 t + 2^42 σ₀ + 2^63 σ₁` that the mask graphs `g` and `h`
are 2-equidecomposable: `s ⊆ g`, `t ⊆ h`, `σ₀` maps `s` onto `t` and `σ₁` maps `g - s` onto
`h - t`. -/
def certB (g h c : ℕ) : Bool :=
  ((c % 2097152) &&& g == c % 2097152) && ((c / 2097152 % 2097152) &&& h == c / 2097152 % 2097152) &&
  injB (permOf (c / 4398046511104 % 2097152)) && injB (permOf (c / 9223372036854775808)) &&
  isoB (c % 2097152) (c / 2097152 % 2097152) (permOf (c / 4398046511104 % 2097152)) &&
  isoB (g ^^^ (c % 2097152)) (h ^^^ (c / 2097152 % 2097152)) (permOf (c / 9223372036854775808))

theorem split_adj {g s : ℕ} (hs : s &&& g = s) (x y : Fin 7) :
    (adjB g x y = true ↔ (adjB s x y = true ∨ adjB (g ^^^ s) x y = true)) ∧
    (adjB s x y = true → adjB (g ^^^ s) x y = true → False) := by
  have h1 : (s.testBit (eidx x y) && g.testBit (eidx x y)) = s.testBit (eidx x y) := by
    rw [← Nat.testBit_and, hs]
  unfold adjB
  rw [Nat.testBit_xor]
  cases hx : (x != y) <;> cases hp : s.testBit (eidx x y) <;> cases hq : g.testBit (eidx x y) <;>
    simp_all

theorem certB_sound {g h c : ℕ} (hc : certB g h c = true) : Equidecomp 2 (toSG g) (toSG h) := by
  unfold certB at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs, ht⟩, hi0⟩, hi1⟩, hiso0⟩, hiso1⟩ := hc
  refine equidecomp_mk ![toSG (c % 2097152), toSG (g ^^^ (c % 2097152))]
    ![toSG (c / 2097152 % 2097152), toSG (h ^^^ (c / 2097152 % 2097152))] ?_ ?_ ?_ ?_ ?_
  · intro a b
    rw [Fin.exists_fin_two]
    exact (split_adj hs a b).1
  · intro a b
    rw [Fin.exists_fin_two]
    exact (split_adj ht a b).1
  · intro i j hij a b
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (split_adj hs a b).2
    · exact fun h1 h2 => (split_adj hs a b).2 h2 h1
    · exact absurd rfl hij
  · intro i j hij a b
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (split_adj ht a b).2
    · exact fun h1 h2 => (split_adj ht a b).2 h2 h1
    · exact absurd rfl hij
  · intro i
    fin_cases i
    · exact isoB_sound hiso0 (injB_sound hi0)
    · exact isoB_sound hiso1 (injB_sound hi1)

/-- `g` against every later graph `h`, one certificate each. -/
def zipB (g : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | h :: hs, c :: cs => certB g h c && zipB g hs cs

/-- Row `i` of the table holds the certificates of the pairs `(i, j)` with `i < j`. -/
def pairsB : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | g :: gs, row :: rows => zipB g gs row && pairsB gs rows

/-- The first rows of the table only (the table is checked in chunks). -/
def chunkB : List ℕ → List (List ℕ) → Bool
  | _, [] => true
  | [], _ :: _ => true
  | g :: gs, row :: rows => zipB g gs row && chunkB gs rows

theorem pairsB_append : ∀ (rows1 : List (List ℕ)) (gs : List ℕ) (rows2 : List (List ℕ)),
    pairsB gs (rows1 ++ rows2) = (chunkB gs rows1 && pairsB (gs.drop rows1.length) rows2)
  | [], gs, rows2 => by simp [chunkB]
  | _ :: rows1, [], rows2 => by simp [chunkB, pairsB]
  | row :: rows1, g :: gs, rows2 => by
    simp only [List.cons_append, pairsB, chunkB, List.length_cons, List.drop_succ_cons,
      pairsB_append rows1 gs rows2, Bool.and_assoc]

theorem zipB_sound (g : ℕ) : ∀ (hs cs : List ℕ), zipB g hs cs = true →
    ∀ h ∈ hs, Equidecomp 2 (toSG g) (toSG h)
  | [], _, _ => fun h hh => absurd hh (List.not_mem_nil)
  | _ :: _, [], hz => by simp [zipB] at hz
  | h0 :: hs, c :: cs, hz => by
    simp only [zipB, Bool.and_eq_true] at hz
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact certB_sound hz.1
    · exact zipB_sound g hs cs hz.2 h hh

theorem pairsB_sound : ∀ (gs : List ℕ) (rows : List (List ℕ)), pairsB gs rows = true →
    gs.Pairwise (fun g h => Equidecomp 2 (toSG g) (toSG h))
  | [], _, _ => List.Pairwise.nil
  | _ :: _, [], hz => by simp [pairsB] at hz
  | g :: gs, row :: rows, hz => by
    simp only [pairsB, Bool.and_eq_true] at hz
    exact List.Pairwise.cons (zipB_sound g gs row hz.1) (pairsB_sound gs rows hz.2)

/-! ### Degrees -/

noncomputable def dg (A : SimpleGraph (Fin 7)) (v : Fin 7) : ℕ := (A.neighborSet v).ncard

theorem dg_add {G : SimpleGraph (Fin 7)} {A : Fin 2 → SimpleGraph (Fin 7)}
    (hA : ∀ a b, G.Adj a b ↔ ∃ i, (A i).Adj a b)
    (dA : ∀ i j, i ≠ j → ∀ a b, (A i).Adj a b → (A j).Adj a b → False) (v : Fin 7) :
    dg (A 0) v + dg (A 1) v = dg G v := by
  unfold dg
  rw [← Set.ncard_union_eq]
  · congr 1
    ext w
    simp only [Set.mem_union, SimpleGraph.mem_neighborSet]
    rw [hA, Fin.exists_fin_two]
  · rw [Set.disjoint_left]
    intro w h0 h1
    exact dA 0 1 (by decide) v w h0 h1

theorem dg_iso {A B : SimpleGraph (Fin 7)} (e : A ≃g B) (v : Fin 7) : dg B (e v) = dg A v := by
  unfold dg
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (e.mapNeighborSet v)).symm

theorem sum_dg_iso {A B : SimpleGraph (Fin 7)} (e : A ≃g B) (F : ℕ → ℕ) :
    ∑ w, F (dg B w) = ∑ v, F (dg A v) := by
  rw [← e.toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show e.toEquiv v = e v from rfl, dg_iso]

theorem even_sum_dg (A : SimpleGraph (Fin 7)) : Even (∑ v, dg A v) := by
  classical
  have h := A.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, dg A v = A.degree v := by
    intro v
    unfold dg
    rw [Set.ncard_eq_toFinset_card']
    rfl
  simp only [h2, h]
  exact even_two_mul _

/-- Degree in a mask graph. -/
def degB (m : ℕ) (v : Fin 7) : ℕ := (Finset.univ.filter fun w => adjB m v w = true).card

theorem dg_toSG (m : ℕ) (v : Fin 7) : dg (toSG m) v = degB m v := by
  unfold dg degB
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [toSG]

theorem ncard_toSG (m : ℕ) : 2 * (toSG m).edgeSet.ncard = ∑ v, degB m v := by
  classical
  have h := (toSG m).sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, (toSG m).degree v = degB m v := by
    intro v
    rw [← dg_toSG]
    unfold dg
    rw [Set.ncard_eq_toFinset_card']
    rfl
  simp only [h2] at h
  rw [h, Set.ncard_eq_toFinset_card']
  rfl

theorem ncard_eq {m k : ℕ} (h : ∑ v, degB m v = 2 * k) : (toSG m).edgeSet.ncard = k := by
  have := ncard_toSG m
  omega

theorem sq_aux (c a b : ℕ) (h : a + b = c) : b ^ 2 + 2 * c * a = c ^ 2 + a ^ 2 := by
  subst h; ring

/-! ### The lower bounds: `K_{1,3}` against `3 K_2`, and `K_6 + K_1` against `K_1 ∨ K_{3,3}` -/

/-- `11` is the star with centre `0` and leaves `1, 2, 3`; `16417` is the matching `01, 23, 45`.
Every piece of the matching has maximum degree 1, but the centre of the star has degree 3. -/
theorem not_two_b : ¬ Equidecomp 2 (toSG 11) (toSG 16417) := by
  intro h
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := equidecomp_elim h
  obtain ⟨e0⟩ := hI 0
  obtain ⟨e1⟩ := hI 1
  have hG := dg_add hA dA 0
  have h0 := dg_add hB dB (e0 0)
  have h1 := dg_add hB dB (e1 0)
  rw [dg_iso e0] at h0
  rw [dg_iso e1] at h1
  have hle : ∀ w, dg (toSG 16417) w ≤ 1 := by
    intro w; rw [dg_toSG]; revert w; decide
  have h3 : dg (toSG 11) 0 = 3 := by rw [dg_toSG]; decide
  have := hle (e0 0)
  have := hle (e1 0)
  omega

/-- `32767` is `K_6` on the vertices `0, …, 5` (vertex `6` isolated); `507851` is `K_1 ∨ K_{3,3}`
with apex `0` and sides `{1, 2, 3}`, `{4, 5, 6}`. With `x`, `y` the degrees in the two pieces of
`K_1 ∨ K_{3,3}`, the second moments give `∑ x = 9 + 2 x 0`, an odd number. -/
theorem not_two_c : ¬ Equidecomp 2 (toSG 32767) (toSG 507851) := by
  intro h
  obtain ⟨A, B, hA, hB, dA, dB, hI⟩ := equidecomp_elim h
  obtain ⟨e0⟩ := hI 0
  obtain ⟨e1⟩ := hI 1
  have hGd : ∀ v, dg (A 0) v + dg (A 1) v = if v = 6 then 0 else 5 := by
    intro v; rw [dg_add hA dA v, dg_toSG]; revert v; decide
  have hHd : ∀ w, dg (B 0) w + dg (B 1) w = if w = 0 then 6 else 4 := by
    intro w; rw [dg_add hB dB w, dg_toSG]; revert w; decide
  have s1 := sum_dg_iso e0 (fun d => d)
  have s2 := sum_dg_iso e0 (fun d => d ^ 2)
  have s3 := sum_dg_iso e1 (fun d => d ^ 2)
  obtain ⟨k, hk⟩ := even_sum_dg (B 0)
  simp only [Fin.sum_univ_seven] at s1 s2 s3 hk
  have a0 := hGd 0; have a1 := hGd 1; have a2 := hGd 2; have a3 := hGd 3
  have a4 := hGd 4; have a5 := hGd 5; have a6 := hGd 6
  have b0 := hHd 0; have b1 := hHd 1; have b2 := hHd 2; have b3 := hHd 3
  have b4 := hHd 4; have b5 := hHd 5; have b6 := hHd 6
  simp only [Fin.reduceEq, if_false, if_true] at a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6
  have qa0 := sq_aux _ _ _ a0; have qa1 := sq_aux _ _ _ a1; have qa2 := sq_aux _ _ _ a2
  have qa3 := sq_aux _ _ _ a3; have qa4 := sq_aux _ _ _ a4; have qa5 := sq_aux _ _ _ a5
  have qb0 := sq_aux _ _ _ b0; have qb1 := sq_aux _ _ _ b1; have qb2 := sq_aux _ _ _ b2
  have qb3 := sq_aux _ _ _ b3; have qb4 := sq_aux _ _ _ b4; have qb5 := sq_aux _ _ _ b5
  have qb6 := sq_aux _ _ _ b6
  have z0 : dg (A 0) 6 = 0 := by omega
  have z1 : dg (A 1) 6 = 0 := by omega
  rw [z0] at s1 s2
  rw [z1] at s3
  omega

/-! ### Certificate tables

`T m` lists the canonical graphs with `m` edges, each with its row of 21 step entries (one per
pair, `0` where the pair is already an edge). `L7` lists the 65 canonical graphs with 7 edges and
`PC0, …` hold the certificates of the 2080 pairs of their complements. -/

def T0 : List (ℕ × List ℕ) := [
  (0, [3679998443521, 3679881003009, 3679748882433, 3678824038401, 3678691917825, 3677620273153, 3670250881025, 3670118760449, 3669047115777, 3660459278337, 3601548181505, 3601416060929, 3600344416257, 3591756578817, 3523039199233, 3051809144833, 3051677024257, 3050605379585, 3042017542145, 2973300162561, 2423546445825])]

def T1 : List (ℕ × List ℕ) := [
  (1, [0, 3679998443523, 3679983763459, 3679058919427, 3679044239363, 3678001954828, 3670603202563, 3670588522499, 3669546237964, 3660973080588, 3602017943555, 3602003263491, 3600960978956, 3592387821580, 3523685122060, 3052396347395, 3052381667331, 3051339382796, 3042766225420, 2974063525900, 2424324489228])]

def T2 : List (ℕ × List ℕ) := [
  (3, [0, 0, 3679998443527, 3679998443531, 3679058919437, 3678001954829, 3672482250763, 3670603202573, 3669546237965, 3660973080652, 3604836515851, 3602017943565, 3600960978957, 3592387821644, 3523685122124, 3056154443787, 3052396347405, 3051339382797, 3042766225484, 2974063525964, 2424324489292]),
  (12, [3679998443533, 3679881003021, 0, 0, 3678691917837, 3677620273165, 3679998443596, 3679044239436, 3677972594764, 3676783509580, 3619868901452, 3618914697292, 3617843052620, 3616653967436, 3527795541152, 3078703022156, 3077748817996, 3076677173324, 3075488088140, 2979113469088, 2429491872928])]

def T3 : List (ℕ × List ℕ) := [
  (7, [0, 0, 0, 3679998443535, 3679983763471, 3679851642895, 3672482250767, 3672467570703, 3672335450127, 3678779998324, 3604836515855, 3604821835791, 3604689715215, 3618650456180, 3549933076596, 3056154443791, 3056139763727, 3056007643151, 3077484576884, 3008767197300, 2459013480564]),
  (11, [0, 0, 3679998443535, 0, 3679058919439, 3678001954831, 3679998443595, 3670603202637, 3669546238029, 3660973080653, 3619868901451, 3602017943629, 3600960979021, 3592387821645, 3523685123148, 3078703022155, 3052396347469, 3051339382861, 3042766225485, 2974063526988, 2424324490316]),
  (13, [0, 3679998443535, 0, 0, 3679044239375, 3679881003038, 3679998443597, 3679044239437, 3672364810326, 3663659532374, 3619868901453, 3618914697293, 3604719075414, 3596013797462, 3527795541153, 3078703022157, 3077748817997, 3056037003350, 3047331725398, 2979113469089, 2429491872929]),
  (76, [3679998443597, 3679881003085, 0, 0, 3679058919510, 3678001954902, 0, 3670603202646, 3669546238038, 3664011853940, 3679998444620, 3604836516948, 3604719076436, 3618694497441, 3549991797921, 3198962107468, 3056154444884, 3056037004372, 3077528618145, 3008825918625, 2429491905696]),
  (1184, [3679998444705, 3672364811425, 3604586955937, 3663791654049, 3596013798561, 0, 3654278972577, 0, 3518723261601, 3450005882017, 0, 3576988435617, 3509210580129, 3440493200545, 3370836296865, 3679998477472, 3619854255264, 3552076399776, 3483359020192, 3413702116512, 3336411579552])]

def T4 : List (ℕ × List ℕ) := [
  (15, [0, 0, 0, 0, 3679998443551, 3679881003039, 3679998443599, 3672482250839, 3672364810327, 3678779998325, 3619868901455, 3604836515927, 3604719075415, 3618650456181, 3549991797930, 3078703022159, 3056154443863, 3056037003351, 3077484576885, 3008825918634, 2459086881962]),
  (30, [3679998443551, 0, 0, 0, 0, 3677620273183, 3679998443614, 3679983763550, 3677620273246, 3677605593182, 3619868901470, 3619854221406, 3617490731102, 3617476051038, 3670192162224, 3078703022174, 3078688342110, 3076324851806, 3076310171742, 3189155825072, 2639402108336]),
  (75, [0, 0, 3679998443599, 0, 3679058919503, 3678001954895, 0, 3670603202639, 3669546238031, 3660973080655, 3679998444619, 3602017944653, 3600960980045, 3592387822669, 3523685123149, 3198962107467, 3052396348493, 3051339383885, 3042766226509, 2974063526989, 2424324523084]),
  (77, [0, 3679998443599, 0, 0, 3679058919511, 3679881003102, 0, 3670603202647, 3672364810334, 3664011853941, 3679998444621, 3604836516949, 3604719076438, 3596380800163, 3527795541155, 3198962107469, 3056154444885, 3056037004374, 3047698728099, 2979113469091, 2429491905697]),
  (86, [3679998443607, 0, 0, 3679998443614, 0, 3679881003125, 0, 3672467570782, 3672232689781, 3664026534124, 3679998444630, 3672467571798, 3679851644067, 3618694497452, 3549859677356, 3198962107478, 3191431234646, 3198815306915, 3077528618156, 3008693798060, 2429491906784]),
  (116, [3679998443637, 3679881003125, 0, 3678824038517, 0, 0, 0, 3645647093877, 3645529653365, 3644472688757, 3679998444660, 3679983764650, 3679851644074, 3678779999402, 3645647094900, 3198962107508, 3198947427498, 3198815306922, 3197743662250, 3164610757748, 2639475542816]),
  (1100, [3679998444621, 3679881004109, 0, 0, 3679058920534, 3678001955926, 0, 3670603203670, 3669546239062, 3664026535082, 0, 3602017944662, 3600960980054, 3596380800170, 3527795541162, 3679998477388, 3056154477652, 3056037037140, 3077528650913, 3008825951393, 2459086914721]),
  (1108, [3679998444629, 3679998444630, 0, 3679058920534, 0, 3679998444660, 0, 3527780861014, 3672482251948, 3664026535084, 0, 3526841336918, 3604836517036, 3596380800172, 3527780861044, 3679998477396, 3527780893780, 3056154477732, 3047698760868, 1836637521060, 1828181804196]),
  (1185, [0, 3679998444707, 3619854222499, 3679058920611, 3618914698403, 0, 3672364811434, 0, 3669546239148, 3660973081772, 0, 3604586955946, 3599889335468, 3591316178092, 3549257794992, 3679998477473, 3619854255265, 3552076399780, 3483359020196, 3173242669280, 2614915795168]),
  (33952, [3679998477473, 3672364844193, 3679998477476, 3663791686817, 3679058953380, 0, 3654279005345, 0, 3669546271908, 3660973114532, 0, 3619868936416, 3552105760992, 3483403061472, 3413760837856, 0, 3078703057120, 3010939881696, 2942237182176, 2872594958560, 2462125689632])]

def T5 : List (ℕ × List ℕ) := [
  (31, [0, 0, 0, 0, 0, 3679998443583, 3679998443615, 3679983763551, 3679851642999, 3678779998327, 3619868901471, 3619854221407, 3619722100855, 3618650456183, 3670192162228, 3078703022175, 3078688342111, 3078556221559, 3077484576887, 3189155825076, 2639402108340]),
  (79, [0, 0, 0, 0, 3679998443615, 3679881003103, 0, 3672482250847, 3672364810335, 3664026534123, 3679998444623, 3604836516951, 3604719076439, 3618694497451, 3549991797931, 3198962107471, 3056154444887, 3056037004375, 3077528618155, 3008825918635, 2459086914730]),
  (87, [0, 0, 0, 3679998443615, 0, 3679998443639, 0, 3672467570783, 3672467570807, 3664026534125, 3679998444631, 3672467571799, 3604836517031, 3618694497454, 3549859677358, 3198962107479, 3191431234647, 3056154444967, 3077528618158, 3008693798062, 2429491906785]),
  (94, [3679998443615, 0, 0, 0, 0, 3678001954935, 0, 3679998443742, 3679881003245, 3678824038637, 3679998444638, 3619868902558, 3619751462061, 3618694497453, 3670192162225, 3198962107486, 3078703023262, 3078585582765, 3077528618157, 3189155825073, 2639475542376]),
  (117, [0, 3679998443639, 0, 3679058919543, 0, 0, 0, 3679983763691, 3668474593517, 3659901436141, 3679998444661, 3679983764651, 3679851644078, 3678779999406, 3645647095028, 3198962107509, 3198947427499, 3198815306926, 3197743662254, 3164610757876, 2639475542818]),
  (236, [3679998443757, 3672364810477, 0, 0, 3663659532525, 0, 0, 0, 3654014730477, 3644487368941, 3679998444780, 3679044240620, 3669516879084, 3659872077036, 3651166799084, 3198962107628, 3198007903468, 3188480541932, 3178835739884, 3170130461932, 3601474820768]),
  (1099, [0, 0, 3679998444623, 0, 3679058920527, 3678001955919, 0, 3670603203663, 3669546239055, 3660973081679, 0, 3602017944655, 3600960980047, 3592387822671, 3523685123151, 3679998477387, 3052396381261, 3051339416653, 3042766259277, 2974063559757, 2424324523085]),
  (1101, [0, 3679998444623, 0, 0, 3679058920535, 3679881004126, 0, 3670603203671, 3672364811358, 3664026535083, 0, 3602017944663, 3604719076446, 3596380800171, 3527795541163, 3679998477389, 3056154477653, 3056037037142, 3047698760867, 2979113501859, 2429491905699]),
  (1109, [0, 3679998444631, 0, 3679058920535, 0, 3679998444661, 0, 3527780861015, 3672482251949, 3664026535085, 0, 3526841336919, 3604836517037, 3596380800173, 3527780861045, 3679998477397, 3527780893781, 3056154477733, 3047698760869, 1836637521061, 1828181804197]),
  (1110, [3679998444631, 0, 0, 3679998444638, 0, 3679881004149, 0, 3672482251934, 3672482251950, 3664026535148, 0, 3604836517022, 3604836517038, 3596380800236, 3527780861172, 3679998477398, 3078703056022, 3078585615525, 3077528650924, 2979113502946, 2429491906786]),
  (1140, [3679998444661, 3679881004149, 0, 3678824039541, 0, 0, 0, 3679998444788, 3679881004276, 3678824039668, 0, 3619868902644, 3619751462132, 3618694497524, 3670250884897, 3679998477428, 3078703056052, 3078585615540, 3077528650932, 3189214579489, 2639475542817]),
  (1187, [0, 0, 3679998444711, 3679998444715, 3679058920621, 0, 3672364811435, 0, 3669546239149, 3660973081836, 0, 3604586955950, 3544442733742, 3618914698673, 3549257794993, 3679998477475, 3619854255269, 3552076399781, 3182755350754, 3173242669282, 2457428068664]),
  (1194, [3679998444715, 0, 3679998444718, 0, 3679058920622, 0, 3654278972587, 0, 3654278972590, 3653339448494, 0, 3619854222580, 3619854222772, 3618914698676, 3413702083828, 3679998477482, 3619854255284, 3191328508129, 3182755350753, 3413702116532, 3601357376290]),
  (1196, [3679998444717, 3679998444718, 0, 0, 3618914698414, 0, 3679998444780, 0, 3672364811508, 3678824039857, 0, 3618914698476, 3619619341745, 3596013798644, 3549287157104, 3679998477484, 3618914731180, 3672335485154, 3595984472290, 3188275054960, 2629008656752]),
  (1456, [3679998444977, 3679881004465, 3679998444980, 3660973082033, 0, 0, 3660855641521, 0, 0, 3660973082036, 0, 3336411547057, 3336294106545, 3317386184113, 3317268743601, 3679998477744, 3679983798632, 3679851678056, 3660929075560, 3660796954984, 3336411579824]),
  (33868, [3679998477389, 3679881036877, 0, 0, 3679058953302, 3678001988694, 0, 3670603236438, 3669546271830, 3664026567850, 0, 3602017977430, 3600961012822, 3596380832938, 3527795573930, 0, 3052396381270, 3051339416662, 3047698760874, 2979113501866, 2429491905706]),
  (33876, [3679998477397, 3679998477398, 0, 3679058953302, 0, 3679998477428, 0, 3670603236502, 3672482284716, 3664026567852, 0, 3602017977494, 3604836549804, 3596380832940, 1844153713844, 0, 3052396381334, 3056154477740, 3047698760876, 1836637521076, 1828181804212]),
  (33953, [0, 3679998477475, 3679998477477, 3679058953379, 3679058953381, 0, 3672364844202, 0, 3669546271916, 3660973114540, 0, 3619868936417, 3552105760994, 3483403061474, 3549287188840, 0, 3078703057121, 3010939881698, 2942237182178, 3008121309544, 2462125689634]),
  (33956, [3679998477477, 3672364844197, 0, 3679998477484, 3679998477492, 0, 3672364844204, 0, 3672364844212, 3679058953648, 0, 2657781582050, 2108967389410, 3618929412464, 3549287188848, 0, 2597652039906, 2048837847266, 3077763533168, 3008121309552, 2462125689633]),
  (35040, [3679998478561, 3679998478562, 3198947461346, 3679058954466, 3198007937250, 0, 0, 0, 3672482285880, 3664026569016, 3552105761128, 0, 3544589568368, 3475886868848, 3549287189282, 0, 3010807761256, 2995775375728, 2927072676208, 3007049665314, 1981192116896]),
  (35616, [3679998479137, 3679998479138, 3198947461922, 3679058955042, 3198007937826, 0, 3670603238178, 3189552220962, 0, 0, 3405187681057, 0, 999932594978, 998993070882, 990537354018, 0, 2786731264801, 381476178722, 380536654626, 372080937762, 587716397857])]

def T6 : List (ℕ × List ℕ) := [
  (63, [0, 0, 0, 0, 0, 0, 3679998443647, 3679983763583, 3679851643007, 3678779998335, 3619868901503, 3619854221439, 3619722100863, 3618650456191, 3670192162740, 3078703022207, 3078688342143, 3078556221567, 3077484576895, 3189155825588, 2639402108852]),
  (95, [0, 0, 0, 0, 0, 3679998443647, 0, 3679998443743, 3672482250991, 3664026534127, 3679998444639, 3619868902559, 3619751462063, 3618694497455, 3670192162229, 3198962107487, 3078703023263, 3078585582767, 3077528618159, 3189155825077, 2639475542378]),
  (119, [0, 0, 0, 3679998443647, 0, 0, 0, 3679983763695, 3679851643119, 3678824038654, 3679998444663, 3679983764655, 3679851644079, 3618694497470, 3668195673532, 3198962107511, 3198947427503, 3198815306927, 3077528618174, 3187159336380, 2639475542826]),
  (222, [3679998443743, 0, 0, 0, 0, 3679998443774, 0, 0, 3672482251006, 3664026534142, 3679998444766, 3679983764702, 3679851644339, 3678779999667, 3670192162227, 3198962107614, 3198947427550, 3198815307187, 3197743662515, 3189155825075, 3601474820528]),
  (235, [0, 0, 3679998443759, 0, 3679058919663, 0, 0, 0, 3669546238191, 3660973080815, 3679998444779, 3679983764725, 3672335451381, 3663747613941, 3654220252405, 3198962107627, 3198947427573, 3191299114229, 3182711276789, 3173183915253, 3601474820756]),
  (237, [0, 3679998443759, 0, 0, 3679044239599, 0, 0, 0, 3672364810494, 3663659532542, 3679998444781, 3679044240621, 3672335451382, 3663630173430, 3669252638137, 3198962107629, 3198007903469, 3191299114230, 3182593836278, 3188216300985, 3601474820772]),
  (1103, [0, 0, 0, 0, 3679998444639, 3679881004127, 0, 3672482251871, 3672364811359, 3664026535147, 0, 3604836516959, 3604719076447, 3596380800235, 3527795541227, 3679998477391, 3056154477655, 3056037037143, 3077528650923, 3008825951403, 2459086914731]),
  (1111, [0, 0, 0, 3679998444639, 0, 3679998444663, 0, 3672482251935, 3672482251951, 3664026535149, 0, 3604836517023, 3604836517039, 3596380800237, 3527780861173, 3679998477399, 3078703056023, 3056154477735, 3077528650926, 2979113502947, 2429491906787]),
  (1118, [3679998444639, 0, 0, 0, 0, 3678001955959, 0, 3679998444766, 3679881004269, 3678824039661, 0, 3619868902622, 3619751462125, 3618694497517, 3527795543274, 3679998477406, 3078703056030, 3078585615533, 3077528650925, 3189214579049, 2639475542377]),
  (1141, [0, 3679998444663, 0, 3679058920567, 0, 0, 0, 3679998444789, 3679881004278, 3678824039670, 0, 3619868902645, 3619751462134, 3618694497526, 3670250884899, 3679998477429, 3078703056053, 3078585615542, 3077528650934, 3189214579491, 2639475542819]),
  (1182, [3679998444703, 0, 0, 0, 0, 3679998444734, 3679998444766, 0, 3672482252022, 3664026535158, 0, 3619854222558, 3604821837046, 3596366120182, 3527795543276, 3679998477470, 3619854255262, 3056154478822, 3047698761958, 3189214579052, 2639343421804]),
  (1191, [0, 0, 0, 3679998444719, 3619854222511, 0, 3672364811439, 0, 3552076367023, 3679058920889, 0, 3604586955951, 3544442733743, 3618914698681, 3549257795001, 3679998477479, 3619854255271, 3552076399783, 3077763533113, 3008121309497, 2457428068665]),
  (1195, [0, 0, 3679998444719, 0, 3679058920623, 0, 3679998444779, 0, 3669546239213, 3660973081837, 0, 3619854222581, 3619854222773, 3618914698677, 3654278974698, 3679998477483, 3619854255285, 3191328508131, 3182755350755, 3173242669290, 2639343422246]),
  (1197, [0, 3679998444719, 0, 0, 3618914698415, 0, 3679998444781, 0, 3672364811510, 3679058920883, 0, 3618914698477, 3619854222771, 3596013798646, 3549287157112, 3679998477485, 3618914731181, 3191328508134, 2633941158118, 3188275054968, 2629008656760]),
  (1198, [3679998444719, 0, 0, 0, 3679998444734, 0, 3672364811501, 0, 3672364811509, 3654513853881, 0, 3619854222582, 3619619341749, 3618914698684, 3549287157105, 3679998477486, 3619854255286, 3672335485155, 3197787736377, 3188275054962, 2639343422252]),
  (1260, [3679998444781, 3672364811501, 0, 0, 3679058920694, 0, 0, 0, 3669546239222, 3663791654329, 0, 3679998446828, 3672364813548, 3678824041841, 3669311360369, 3679998477548, 3198962141420, 3191328508140, 3197787736433, 3188275054961, 3601474820769]),
  (1268, [3679998444789, 3679998444790, 0, 3679058920694, 0, 0, 0, 0, 3672482252220, 3664026535356, 0, 3679983766762, 3544457416049, 3475754716529, 3548215512867, 3679998477556, 3679983798506, 3672335485298, 3663747647858, 3670192196387, 3326664019748]),
  (1457, [0, 3679998444979, 3679998444981, 3679998444985, 0, 0, 3672482252217, 0, 0, 3660973082044, 0, 3604586958058, 3599889337580, 3577340759416, 3509695024504, 3679998477745, 3679983798633, 3679851678060, 3660929075576, 3660796955000, 3336411581872]),
  (1460, [3679998444981, 3679881004469, 0, 3679998444988, 0, 0, 3672482252220, 0, 0, 3679998445492, 0, 3336411547061, 3336294106549, 3336411547068, 3328895354300, 3679998477748, 3679983798634, 3679851678058, 3678780033834, 3670192196394, 3336411579828]),
  (3440, [3679998446961, 3619751464305, 3551973608817, 3679998446968, 0, 0, 0, 3672467574136, 0, 3445308263793, 0, 0, 3604689718648, 3385061281137, 3317283425649, 3679998479728, 3672467606896, 3604689751408, 3445308296560, 3437777423728, 3369999568240]),
  (3873, [0, 3679998447395, 3679983767331, 3679058923299, 3679044243235, 0, 3670603206435, 3670588526371, 0, 0, 0, 0, 3582728343331, 3582713663267, 3513996283683, 3679998480161, 3679983800097, 3617490767649, 3617476087585, 3548758708001, 3405114281761]),
  (33867, [0, 0, 3679998477391, 0, 3679058953295, 3678001988687, 0, 3670603236431, 3669546271823, 3660973114447, 0, 3602017977423, 3600961012815, 3592387855439, 3523685155919, 0, 3052396381263, 3051339416655, 3042766259279, 2974063559759, 2424324523087]),
  (33869, [0, 3679998477391, 0, 0, 3679058953303, 3679881036894, 0, 3670603236439, 3672364844126, 3664026567851, 0, 3602017977431, 3604719109214, 3596380832939, 3527795573931, 0, 3052396381271, 3056037037150, 3047698760875, 2979113501867, 2429491905707]),
  (33877, [0, 3679998477399, 0, 3679058953303, 0, 3679998477429, 0, 3670603236503, 3672482284717, 3664026567853, 0, 3602017977495, 3604836549805, 3596380832941, 1844153713845, 0, 3052396381335, 3056154477741, 3047698760877, 1836637521077, 1828181804213]),
  (33878, [3679998477399, 0, 0, 3679998477406, 0, 3679881036917, 0, 3672482284702, 3672482284718, 3664026567916, 0, 3604836549790, 3604836549806, 3596380833004, 3527795575018, 0, 3056154477726, 3056154477742, 3047698760940, 2979113502954, 2429491906794]),
  (33908, [3679998477429, 3679881036917, 0, 3678824072309, 0, 0, 0, 3679998477556, 3679881037044, 3678824072436, 0, 3619868935412, 3619751494900, 3618694530292, 3670250917665, 0, 3078703056116, 3078585615604, 3077528650996, 3189214580513, 2639475543841]),
  (33942, [3679998477463, 0, 0, 3679998477470, 0, 3679998477494, 3672482284702, 0, 3672482284726, 3664026567924, 0, 2462360568990, 2462360569014, 3596380834028, 3527795575020, 0, 2454844376222, 2454844376246, 3047698761964, 2979113502956, 2429477225716]),
  (33955, [0, 0, 3679998477479, 3679998477483, 3679058953389, 0, 3672364844203, 0, 3669546271917, 3660973114604, 0, 3619868936419, 3552105760995, 3618929412457, 3549287188841, 0, 3078703057123, 3010939881699, 3077763533161, 3008121309545, 2462125689638]),
  (33957, [0, 3679998477479, 0, 3679998477485, 3679998477493, 0, 3672364844206, 0, 3672364844214, 3679058953649, 0, 2657781582051, 3552105760998, 3618929412465, 3549287188856, 0, 2597652039907, 3010939881702, 3077763533169, 3008121309560, 2462125689635]),
  (33962, [3679998477483, 0, 3679998477486, 0, 3679058953390, 0, 3654279005355, 0, 3654279005358, 3653339481262, 0, 3619868936426, 3619868936554, 3618929412458, 3413760837866, 0, 3078703057130, 3078703057258, 3077763533162, 2872594958570, 2462360574612]),
  (33964, [3679998477485, 3679998477486, 0, 0, 3679058953398, 0, 3679998477548, 0, 3672364844276, 3678824072625, 0, 3619868936428, 3619868936556, 3618929412466, 3549287189872, 0, 3078703057132, 3078703057260, 3077763533170, 3008121310576, 2393422991140]),
  (33972, [3679998477493, 3679998477494, 0, 3679058953398, 0, 0, 3679998477556, 0, 3679998477748, 3679058953652, 0, 2657781582058, 2642749196658, 2634293479794, 3670250917668, 0, 2597652039914, 2575103461746, 2566647744882, 3189214580516, 2462125690657]),
  (34224, [3679998477745, 3679881037233, 3679998477748, 3660973114801, 0, 0, 3660855674289, 0, 0, 3660973114804, 0, 3679998479792, 3679881039280, 3660973116848, 3660855676336, 0, 3198962142640, 3198844702128, 3179936779696, 3179819339184, 2462125756192]),
  (35041, [0, 3679998478563, 3198947461347, 3679058954467, 3198007937251, 0, 0, 0, 3672482285881, 3664026569017, 3552105761130, 0, 3544589568370, 3475886868850, 3552105761578, 0, 3010807761258, 2995775375730, 2927072676210, 3010807761706, 1981192116900]),
  (35042, [3679998478563, 0, 3679998478566, 3679998478570, 3679058954476, 0, 0, 0, 3552105761081, 3664026569080, 3552105761129, 0, 3544589568369, 3596380835184, 3549287189283, 0, 3010807761260, 2048720406898, 3077748854192, 3010807761708, 1981192116897]),
  (35128, [3679998478649, 3619751495993, 3078453496121, 0, 0, 0, 3679998478712, 3198947461496, 0, 3679058955046, 3619751496056, 0, 2657649461624, 3617872448294, 3450519722657, 0, 3078453496184, 2597402478968, 3075634924326, 2893249813153, 2274910837409]),
  (35176, [3679998478697, 3679998478698, 3679998478700, 0, 3679998478712, 0, 0, 3672482285944, 0, 3664026569514, 3405187680617, 0, 3405187680620, 3405187680632, 3397671487864, 0, 3198947462576, 3198947465648, 3198007941796, 3189552224932, 999932595632]),
  (35184, [3679998478705, 3679998478706, 3191431268722, 3679998478712, 0, 0, 0, 3191431268728, 0, 3664026569516, 3679998479728, 0, 3619751497136, 3617872449316, 3662734727841, 0, 3191431269744, 3010807762352, 3182623234721, 3007049666340, 2638888408736]),
  (35617, [0, 3679998479139, 3198947461923, 3679058955043, 3198007937827, 0, 3670603238179, 3189552220963, 0, 0, 3679998480161, 0, 3405187682084, 3404248157988, 3395792441124, 0, 3198947462945, 2786731265828, 2785791741732, 2777336024868, 3405187747616]),
  (35618, [3679998479139, 0, 3679998479142, 3679998479146, 3679058955052, 0, 3672482286378, 3670603238188, 0, 0, 3405187681059, 0, 3405187681062, 3404248156972, 3395792440108, 0, 3198947462948, 3198712584852, 3030537771684, 2961952512676, 999932596004]),
  (39584, [3679998483105, 3672364849825, 3679998483108, 3596145957537, 3618929416868, 0, 3518987541153, 0, 3549287193252, 0, 3449345317537, 0, 0, 3472128776868, 3395909884580, 0, 381476182689, 373842549409, 297623657121, 220465240737, 150823017121])]

def L7 : List ℕ := [127, 223, 239, 254, 1119, 1143, 1183, 1199, 1214, 1246, 1259, 1261, 1269, 1270, 1459, 1461, 1465, 1468, 1972, 3306, 3308, 3441, 3448, 3875, 33871, 33879, 33886, 33909, 33943, 33950, 33959, 33963, 33965, 33966, 33973, 33974, 34028, 34036, 34225, 34228, 35043, 35046, 35050, 35052, 35129, 35177, 35178, 35180, 35185, 35186, 35192, 35619, 35622, 35626, 35628, 36208, 36272, 36641, 36644, 39344, 39572, 39585, 39588, 102176, 104096]

def PC0 : List (List ℕ) := [
  [16184812016898492988391552, 16184812017144783559458944, 16184811981371073206681728, 16184811764635341204489216, 16184811764943204409934848, 15920359241656213723678720, 15920359241902504294746112, 15920358953927214809221120, 16184811443533965430883456, 16184747150110500690331776, 16151109620136590320863360, 16184747150079714343782528, 16184747132069713878714496, 16184747149248483557378304, 16039091820471127734501376, 15920359097483850988656640, 16038446184428547900194816, 16039091334724481697464320, 15013886348212318771365888, 16184811299392389046602880, 15287119411309433644402688, 16030181629069019928611072, 16076860970528887464281088, 16184806885833967958787072, 16184806741753964238242816, 15622843400655133573417984, 16184808182892650794353664, 16184742178211278906001408, 15920353498159313944872960, 16184741025294172312111104, 16184743619288392831928320, 15920354651045634148173824, 16184743331066812766947328, 16184743619257606485379072, 16184743475146816453937152, 15920354362885626742737920, 16033729315433448928198656, 10528003861448147210407936, 16038443305260593562796032, 8110743669006830631126016, 13242771845867289096294400, 12633810236124699292600320, 13540282664264069434903552, 10526970844057094241388544, 16076856920372254362091520, 12638976333517944565792768, 16076727793132952069685248, 15920291095385675571206144, 12638459824653094389549056, 16076146720694630218809344, 12638975901185573555012608, 12638975901247146206169088, 12638975901493436794011648, 12638975901493436798208000, 16076146594593840669214720, 10420503281243222728294400, 14716826470148889335841792, 14716826470210461978607616, 14716826740391256028872832, 13923466541285720027414528, 14716762050686207975753856, 14716826614290465950793856, 12638971561791419317338112, 12336750466244418204680192],
  [16184812032661091650633760, 16184812027919997480206368, 16184811906775806598185984, 15622785261941523138745344, 16184811906806592789545984, 15919843001032626812227584, 15919841987238994259251232, 16184811477029487592342528, 15622849845803183092274176, 15321144120858224778810368, 16150657753473487311212576, 15622785282260497753707520, 16183714039344524374839296, 16183714039067447440445440, 16183713886551990536769568, 16183714032356028466597920, 16170217302758872756396288, 15622849865321709215683584, 15622849721210919182144512, 15920359095082517610370080, 15321208705674257027313664, 10796586700310473579040800, 16184809479335607479075840, 7808587815625745224436736, 16184809047341886940939264, 8109194672276831498014752, 16184809479366393653658624, 16184809191452676836066304, 10225332815841295556678656, 10225849181672593630954496, 16179063030673717281820672, 10225720054464077664093184, 16183711465823210888630272, 10225139125028521606386688, 15622845272494518518715392, 14646578435204417311485984, 16183708007102677004718080, 16183709303576419727708160, 12630197964975569808397312, 14716311450941992849125376, 12634846402618480921677824, 14707918178663309608227840, 15914608773254595483934720, 12638978475261316165534720, 12638978475261316161339392, 12638849348052800198673408, 16098870420361833080823840, 15919195673958755655095296, 12638978474491658026094592, 16174347432661281874780192, 14716311450941992043810848, 12638978474491658156113952, 16174347860221771477295104, 10527999809690740217384960, 14675507108970933928333312, 10796591310870523384303648, 14666142353777328827404320, 14716824215912557581434880, 14716822195559942155407392, 14644968805913385759674400, 14716826660593099619696672, 10829643293274627783135232, 8110738486005742242504704],
  [16184812028658869294071824, 16151755341118642419926016, 16184747343202334940334080, 16151690777575957087651840, 16184811906806592789545984, 16171253547942091834793984, 16171253512476244836360704, 16184811621078704976823296, 16184811621109491298206720, 16184747057474446989199360, 16184746913363656957757440, 15853148220959956966312960, 16171317963248618990215168, 16171317821416017045233664, 16171317675057825242423296, 16170220049914929875005696, 16184811477029487600733184, 16184811332918697567194112, 15916226737204375347799040, 15916226735018546217100288, 15920294387921623470583808, 16114563989681342253138944, 16114563845601338532594688, 16175899701732501788624896, 16184163411299307377199104, 16114499282058653200353280, 16171251116561243075518464, 16184809479366393653658624, 16138837455245203692618752, 16184809335532680541930496, 16184809191452676836066304, 16184744771897636232955904, 16184744627786846201513984, 16184806885926326841148416, 16184742322229709881018368, 16094742815461351201447936, 16171314234624369297203200, 8040500737390521516819456, 14644839678150716997766144, 12633813672372313414174720, 14711469322424477386023936, 10526780282982726131254272, 12630004273423924027459584, 12572865488335129105399808, 12630004278103445515280384, 14707337249319846457379840, 12638462110230453962147840, 12630004273300778725147648, 12638268419417680011855872, 14666143512759341492995072, 12638849348052800194478080, 14716182323948980087555072, 14607134538220652823847936, 14607198959992291422380032, 10779998611457780969906176, 14565940799012523859773440, 14716826803441650812059664, 14716825512878881578680320, 14716825368737305198593024, 14716825368798877841358848, 15018915142749648868950016, 14712627565626904189943808],
  [16184295392985144648270849, 16179646815910690031666176, 16151755052897062495454209, 16179065744057308366770176, 16184811906806592789545984, 16184811764635341204489216, 16184811764419836900279297, 16112952613297133333778432, 16184811764696913809507329, 16184811764943204409934848, 16183714183147451156795392, 16028632462859195362853120, 16183714039067447440445440, 16028632462859195346075648, 16039091422219223288529921, 15461440965507531835191296, 15622850007677679217677312, 15853083802728732651688960, 16098877318961667449565184, 16039091406117971012109312, 16179644246360812112872449, 16141356877227029535264768, 16075179182862596518842368, 16033923006246222878490624, 15817050287498678608365569, 16151750176096800378749952, 16179062886562927235698688, 16071692747370648297309184, 16112948603162722690011136, 16070530315165227576070144, 7927385302731666270732288, 16184809479366393653658624, 15815439656882420502893568, 16184808182892650794353664, 16183710600604316332068864, 16028630015715747840933888, 8066260586980989369061376, 16136641711023597195239424, 16065817677966082366914560, 16151233090573285657186304, 10509412962245498100518912, 12495710103528368780611584, 12638976306118389679521793, 12572733334400075167695872, 16098874303872085684002816, 12638268414645800604271616, 12572862461916454390337536, 12412616715293471550750720, 14565941947373280004408320, 12633813672618603481923584, 14565941947958220190388224, 16098873878281920899592192, 14675505235684612346220544, 10654745028075792518103296, 14565748256560506054116352, 14716826809352625314594816, 14715730347224763640840448, 14716826664749253581079553, 14683254885808194829942784, 10658871194577433053905664, 14904185921659553711267840],
  [16184812032384014703656992, 16184812032876596030341248, 16151755467003927304601856, 16184295519085933746979104, 16184811981371073206681728, 16151755433539191275782400, 16151755433262114341388544, 15515351968881619958251520, 16184295501106719492145440, 15854181781514149938860288, 16039091926622381547732992, 16114566761743668954006272, 15816993127174474083352832, 16038575412523856012788000, 15515415940587978091413504, 16184295041743955534287104, 15817057387379489222181120, 15817057242991622247956736, 16076861093951266738946336, 16184808738493468508192768, 16184808738524254816993280, 16184806432997904937418752, 9275468910610759733673984, 11689115846801566248009728, 11689113541244430042857472, 11688599337474921171386368, 11688598184865677858439168, 11688598184588600924045312, 11688597031671494361612288, 8569335347158496129351680, 11688599330794288523116576, 9275983115396216829149184, 9275983115334644178026496, 11683947297585351432208384, 16039090057953991633420288, 9168554952692755633537024, 9168554952661969310056576, 9168549278157225148841984, 14068670822193088354713856, 13961239273055384251138304, 13961236967775324856647680, 13961235814858218294214656, 13961236967713752207589504, 13961238120169063898939648, 13961238119891986966642944, 13961236966974880393724160, 11567222031284143844360448, 15741516855470876413923328, 13960720473657124755865888, 16037927948296917311033600, 6825665172578339918577664, 16039086599510530921611264, 10680828852020833066434816, 14831425605990854236311808, 1758651199350763275487232, 15741578824773042059087872, 16038568234107103124918528, 16038571530460555377119488, 10685020715278742230417536, 13922950337328637798924544]]

def PC1 : List (List ℕ) := [
  [16151755467281004637454464, 16151238958446940770009216, 16176031376293954563604992, 16176031363025048172495360, 16176031360746860054577672, 16180679946472272619896960, 16184811999381073671749760, 16184811981371073206681728, 15853084200734345429780608, 15853148728349393103620224, 16151755433446832303243648, 16038446326291952268492800, 16151755395487292876391296, 15497338774768409011830784, 16184746987958923836786816, 16068080878752175986065536, 16180614915316088328686208, 15853600261812085799796736, 16184807579388310573842440, 16184808738216391611547648, 16176028088037305864978432, 16184807585884225174274048, 11689115846586062019297280, 11680335192712617203597312, 11689115846832352590364672, 11680335190434429085679624, 11684983776159841650802688, 11680335190496001728446464, 11689114694161536605290496, 11689113541244430042857472, 11684981470387201183416320, 11689112388388896137904128, 11689114693607382753411072, 11689112388081032882225152, 9168555022177524674723840, 16184744105650764285804672, 16184742934754443579687040, 16184742952733657712885888, 13952457541906835888930944, 13952458676844728177655808, 13961239318896223973801992, 15853599111050024175339648, 13952458676813941868855424, 15723953159936592119873536, 6808109634712250396246016, 13961238120661645103988736, 13961238120630858780508288, 13961235814858218294214656, 13961236967713752207589504, 4432166712441631020744704, 6161893492821376561053696, 13961234715909540490543104, 4440943886475122065342464, 16030308422119902969077760, 16039023350821024751421568, 16030308694578883826556928, 16039023476921814282143744, 4440943438718802863849472, 2018970392773608007532672],
  [16184812032661091650633760, 16184812027919997480206368, 16184811981432645857837120, 16151755415990985730031936, 16114566815465806982283520, 16151755433262114341388544, 16151755415252113876320512, 16039091926560808904966208, 14716829329398099320258560, 16184811972227534520582432, 16184811991930782884036896, 16039091921357919878135840, 15515416102708768592117824, 15515415940587978091413504, 15854245735210507611148544, 15817057260724545784922368, 16184295194905925302358528, 16184809857637976178196544, 16151753323783086019739648, 16184809803946624339181632, 9168550428611428076814336, 16184808738524254816993280, 16184806432997904937418752, 9242932294036400917053440, 11548111187183427679420480, 11548111187214214000803904, 11548111187214213996609536, 11622488423083905707540736, 8713958073790624151273472, 9168550431074333856661504, 9168550431012761205538816, 11584781061828100995284992, 10829576998278209919422464, 9275985420953353021685760, 9275984267759169524858880, 9275984268313323393679360, 9275983115396216829149184, 11689113532100891356823584, 13961235850878219230642240, 13961236985785325323812864, 13961236967775324856647680, 14035613086440047681601792, 14035614239080077309640960, 13961235849800697835421952, 14068671984161374653776384, 11689115839628352424378400, 13961236982491188621213728, 16037992926223536327495680, 6788477707144985481707520, 6825665172578339918577664, 9242412344399449522110496, 11585814009765184152404224, 6858721751504410823753728, 1461143263385424814018560, 6858725158196053984018464, 15741578950873831594004480, 10685020715309528555995200, 6490967126695714934489344],
  [16184812028658869294071824, 16076345144258448433611520, 16184811999381073675944000, 16184811999411859997327424, 16151238924428050473943296, 16151238906418050008875264, 15920294533971951977762816, 15920294533694875043368960, 15916162457388466527281152, 15916162311030274724470784, 15920294241286354708213760, 16071696422888485297340416, 16150657403925546166915328, 15816024370203942692339712, 15816024082013148944547840, 15588695685420004388390912, 16114564620185290085007424, 16151753323506009357975552, 15911447178691801656657920, 15919710888258607245232128, 15920291651633006147338240, 16171252269201280758718464, 16184808738524254816993280, 16184807585853438852890624, 16184807585884225174274048, 16184806432997904937418752, 15920290499208480733331456, 15920289346291374170898432, 16184807516430274673016896, 15920289799189009749051392, 6825668664763626354769920, 11622482748240507672133888, 14035614326851891529646080, 14035613173657708032819200, 13956074220950251180130304, 11689112388388896137904128, 11684982614868854504161280, 15919190920457718889320448, 13960721629837581716291584, 15919192216931461612310528, 11684980315715274050666496, 13960721611827581236543488, 12630001992526084868931584, 10828998232135900370862080, 12638845621644891079573504, 12638844612869360865771520, 12638844468758570832232448, 11584777570412472698437632, 11584777569642814559092736, 11622484985051774559256576, 10812469949476642933997568, 16038570521654238831448064, 10829576569024468095107072, 8713958545344768741867520, 8713956383898422574448640, 4176363715693576520730624, 4407370364504651479908352],
  [16184812016836920337236032, 16184812016621416033026113, 16151238958385368118853696, 16151238958693231374631168, 16151755467527295242076416, 16100621073251724548899136, 16184295507787352140415232, 16184295490085214924833024, 16184295471798137525371136, 16179646870094621981016832, 16071693215815447007510529, 15515416583960644372414464, 15816024709623199349882880, 16183713969305633683411200, 16039091784420339711230016, 16179644750763970378367041, 16151751017425505901117441, 16151750950680752048603200, 16033731764239392391577664, 16184807585299285067988993, 16184808738216391611547648, 16184806432659255404298241, 16184808738000887307337729, 16151234423867473909547072, 16184808738493468508192768, 16184808738277964216565761, 16184808738524254816993280, 11548111204639291453505536, 16184808687295809059848256, 11584783331919394398404608, 10828996647532940847386624, 16150655742541486895529984, 9275987724755669182709760, 9275985419444823605280768, 9275985419475609926664192, 16183710003842181316608000, 11286694179867267149987840, 16183711069264550616498432, 13961239327023813924225024, 16183711105007474597560576, 13960722818189750056779776, 16183709934080367559573760, 11324399307267021667368960, 11689115839628352422281216, 13956074202971036774301696, 13961239273301674851565568, 6788481179657827053600768, 6825668664763626354769920, 11622485054598092625084416, 13961234733365387223138304, 16039024521748132777166848, 13998939878313622197829632, 9149959568720751948857344, 11622482748271291846492160, 3878273902011877732257792, 13997325617743322250350592]]

def PC2 : List (List ℕ) := [
  [9011537344905229774258177, 16151238942930632678834208, 15622204769640725037977632, 16184812032384014703656992, 16183714451388710193729536, 16184295523549950970429728, 16183649881350114463715360, 16184295519085933746979104, 11424150086313025502380320, 15622850009155422312730624, 15622850008878345378336768, 15853084227549239298756640, 16184295102824025484693536, 16179646777520141130273280, 16184809886453976918949889, 9275988838851223215996929, 16184809889163173536235520, 9275468870496186091634688, 16184809886731053698154497, 16184809889193959727595520, 11683953039881601707802656, 9262041946521619126190080, 11688601623575108169891840, 8713957765681215206260736, 10829002805290908183040000, 8713957765527283578339328, 6858722903220854861266944, 8110675754711360971243520, 16183648052888665751425024, 15920293538342187101655072, 13997911481580605659021344, 9275988859139409355866112, 9011467018377831850901504, 9275983095908474883833856, 15919196349503097800884256, 14068670892231979046141952, 16183712265005436323889440, 14068669739037795549315072, 15919195529847965619458048, 16150655735583777048625184, 14068670883273158305120288, 14064024575581907012682240, 14064024575581907014779424, 12633813667631218740428832, 14716182323733476043391008, 5995055589011482863599616, 16183709303576419727708160, 14068668526518362827817472, 15768372209333186079105024, 14716822918884660985462784, 12941064954274660041654304, 14716826660593099619696672, 14683254878604194646851616, 4399622920652305328112128, 6594272004651406020706336],
  [16184812032876595900317700, 16184747469303128533239808, 16184812032599518984798228, 15853148797834125641779204, 15853148797834125633390592, 15622785282260497760000000, 15915000411520664128729088, 15920294373821490611105792, 16184811476967914941188096, 16184811620524551114328068, 15622849721457209801447424, 15622849721149346530990080, 15920358809877997579939840, 16114564685206009671614464, 9168555001735404490653696, 16175900990324953759942660, 16184746208295233138001920, 11585816362856424178515972, 9168549238258179546120196, 15920293935485787066925060, 16184809889193959727595520, 15916161864813276127363076, 11689118131855013884002308, 15920293937456111870345216, 15920293936901958012043268, 16180613995205179843086340, 16184745634376551451658240, 15920293111058774399979524, 15920290372553541603627012, 14069188554167867435712512, 14069188553890790507610116, 14069186248610731230560256, 14069187400973683934691332, 14716182319300245965506560, 11622482728075462269042688, 11622482728352539197145088, 15853598908168145058465792, 9275983095939261209444352, 9275983095908474881769472, 14607198955312769934559232, 14716763252584366549764096, 14716763252584366541373440, 14682673669536151298377728, 14682673669505364968605696, 9275983115334644178026496, 15622781863131174821500928, 11689112385925990106660864, 14565942673006930925979648, 14716826802056266163159060, 14716822918884660985462784, 8679868510445790420860928, 8679868510384217763414016, 15018916295574396446263296, 12941066844031545437657088],
  [16180679960233760123781136, 16180679957986358354509840, 16143491302015007264342528, 15832488444225284625926144, 16143491284035793114366464, 15815443601472726943940608, 15920294373821490615300098, 15513866882099508456472576, 16184811476967914941188096, 16076344822572131884744704, 16076344534381338136952832, 15920294390384529776848896, 16114564685206009705168898, 16114564685206009671614464, 16184293380052033007026176, 9262041954710781730095104, 11585816363133501091938304, 11688601623575108169891840, 11548111204947146119315456, 16138840602654412671844352, 16184809889193959727595520, 16151236814979808343654400, 15832487433694933862842368, 15853147788781518497906688, 16184806432997904937418752, 9275468892877844253966336, 16030180316555617419935744, 15853147250544188426684416, 14065056483526142838505472, 15605158983102574203502592, 14035614326851891529646080, 14069186248610731230560256, 13960722764467610984120320, 13960721629837581716291584, 16134126249209975626007056, 15837070913638102265300992, 13960721611827581236543488, 14060405589811474322423808, 13960719306024154426769408, 10828998337425408716210176, 14666145530679829220818944, 8944320905415376417521664, 14682609249765614995636224, 13960718207106262946578432, 16038571369694363189264384, 11689112385925990115049474, 10812470075577698788343808, 14683253646904864826982656, 14716825512140009766912002, 14716824215912557581434880, 14716822918884660985462784, 11538291608023053703200768, 4407370526563869451091968],
  [16184812032661091619176450, 15920294946016137813430280, 15853084234229867649959936, 16151755433539191275782400, 16151755415252113876320512, 15853083678290400369461248, 16184746913363656957757440, 16183714240040581348724992, 15622785445274087394906112, 15622785157545088547559424, 16076861205336192503005184, 16179451990283186140678144, 15515350991107949674430464, 16176029234766361521061890, 16184809889163173536235520, 16114564685206009671614464, 15853147773265214768808192, 8569341093766872082939904, 15920293937456111870345216, 16151236814425654890102786, 16151236814671945490530304, 11689118132409167742304256, 11688601623575108169891840, 16180676667328376361484290, 16184806432997904937418752, 11689113521602758625656832, 11689113521541185968209920, 16184744174889210508017664, 9167005495675333609259264, 16184741869332074302865408, 16183712222427948286869760, 13960722818189750056779776, 15853599196328146023548928, 15853599052217355992107008, 11622485033909681832165376, 14068669739591949420199938, 14068670892231979046141952, 6824635642939345723785216, 13961236985785325323812864, 13961235814858218294214656, 11622485054598092625084416, 14682609105931893306556416, 15853078942337573484367872, 11689113540967353121177600, 16039085464603424826343424, 14565748982224943297069056, 6526545470966905284657152, 14716759508197509564465152, 10795424131167133493166080, 10795424131105560835719168, 4440945996446740434649088, 8713956383898422574448640],
  [15853084234229867649959936, 16151238942407264623919360, 16151238924705127408337152, 16151238906418050008875264, 16113533739334446948025088, 16184747057505233318971392, 16184747057474446989199360, 16150657473687359923949568, 15916227020992724510711808, 16076344840582132364492800, 16179644798051766465757193, 15515350990830873012666369, 16176029234027489707196417, 16184293380052033007026176, 15816992168180445236756481, 15854180806449650527698944, 11689118129607612148285441, 15920293936901958018334721, 15815442642170834826952704, 15920293937456111870345216, 11688601623575108169891840, 11689118132409167742304256, 16180676667820957568630784, 16184807585884225174274048, 11688598165655019287937024, 11689113521541185972404225, 15621687267762942798594048, 9242932294282695816642560, 16184743022279967195070464, 16184743022249180865298432, 15906800142195872791527424, 15837067166819142739232768, 16150654503884463100002560, 14060407897862302916149248, 16150653438462093800112128, 16150652285544987237679104, 14060406744975982656225280, 13960721629837581716291584, 16038572086892603847999744, 16038570951708420812046592, 13961235814858218294214656, 16150652738196332211212288, 11689114693607382753411072, 10828998358236956225208320, 14565749126058664986148864, 14716826801225035364171784, 11622999224133198891515904, 14712694594846400739016704, 14683123023265420444434432, 14829681866539789723369728, 10795940083045643897143296]]

def PC3 : List (List ℕ) := [
  [16184812032876595900317700, 16184812030937057388920840, 16101137595354693784044032, 16176031052575745295524356, 15622204373605423687665664, 15622204373574637357893632, 15319982423522391957184516, 16101137471501306119069696, 16180615232815463904840192, 15321143435277554447091716, 15622784827115465242378244, 16076858387402241324646408, 16143484537859057203053064, 6817406768542217899442176, 16141681707904386979661824, 10828486132919741112713220, 15920293937209825569079300, 16180677815966184704606208, 16072726312542789703860232, 8712925897051258742734848, 10828486296456702581606400, 16101134285701549312213504, 15622200211694432102191104, 16184807585884225174274048, 14069185076021166925250564, 13241615569203086999224324, 15622203776566213897945088, 13985515236283054354071616, 15622203238667533408077824, 13985511817553957756338184, 16184743022279967195070464, 16184743021448736406568964, 16184741869332074302865408, 11688598164669856865157120, 12638268275583692034801668, 12638268275614478343602176, 11418917005387254731177984, 11539847079333938757697536, 12634717561077104095789064, 14060407897246576408788996, 8108416046695473289953280, 14673699328544291593125888, 16184744835810048153291264, 15756947478783635023464448, 14716179588645507960930304, 11689114691359981047185412, 9275468912581084570779648, 14065053023081575236304896, 10828997658309569341849600, 4328865979248985899270152],
  [16184812030906271067537416, 16179646944566744620990976, 16184811972750902044918272, 15622204229463847326451712, 15621687719890911645143040, 15315269134392016683147264, 15315268846201222935355392, 16176031108545280921837576, 15321143435277554413537280, 15621751808831610995998722, 15621751579165622186151936, 16151751013731146831790088, 16184809884945447267631106, 8712925898529002370531328, 10829002640614710933848066, 15920293937209825560690688, 15919260919787988434681858, 15919260919787988430487552, 16184809888886096874471424, 16184293380052033007026176, 15621686441150096743731200, 16151236808514680379179016, 16184807585853438852890624, 16184806432997904937418752, 15622203776566213897945088, 15621687267239568823418882, 12633555132503645553164288, 15621686584983807695392768, 15905767126498078483546112, 16184743022249180865298432, 16184741869332074302865408, 16183710003842181316608000, 16096422314964781367558152, 12637235257946350608711680, 16096422314964781350780928, 14060407897800730273382408, 16171314936829669397495808, 16171313786190750921523200, 16171313783943349150154752, 10526258464215156099514368, 14673695728268224649756672, 10828480696485648358473728, 11538297552862539923456000, 14069186248333654308880384, 11688598182371985549819904, 11689113539335677897146368, 11689113539274105239699456, 10828995496586146244231168, 10177936248925089328005120],
  [16184812032599518968020996, 15914483649900066990204932, 15622204659056234972841984, 16150657760154119957385216, 16184747201308160100927488, 16184746913363656957757440, 16143426434642074813860352, 16180612689526326904817670, 15614520685277887923814404, 16076858385431916487671810, 16151748712699600505438214, 15914612336032909350797314, 15919260915354757614403588, 15916161864320707769466880, 15854177347790694118391812, 16114563532042612640874498, 16072727469646836408549376, 11623001542743749990350852, 15914612338311097376440320, 16113531667537881936723968, 9129816859622743206395904, 16184808738524254816993280, 15909894476949579196669952, 16114500121694110664949760, 9275472328908856191156228, 15589142926468486365513728, 16150655742541486895529984, 16184745325558915418619904, 16184744174919996850372608, 16184744174365842992070660, 16183711157005578510925824, 16184744174889210508017664, 14035616630407916817612800, 16184741869332074302865408, 10647191695394754020802560, 11539844777994527040667648, 12632522112865193249734660, 14566911412798714129940480, 16184743475146816453937152, 14673699472378013282205696, 11623001562939575316905988, 11538295250999754229153792, 14069185095724411012710400, 14711466733694682762575876, 14645549882784937948479488, 14669566969680980478001152, 10828998232166686692245504, 12939902825468340852555776],
  [16176031322571816298349056, 16151690777575957087651840, 15421799357786568397963264, 15919713605829138118084608, 15919713317884634974914560, 15915000312511822825529344, 14925945113638835182658048, 15614520684723734063415297, 15614520167082455799498752, 16151751017425505901117441, 16180677813503278725496833, 16184293375372511586320385, 15916161864320707786244097, 15906862370965216139936256, 15609806736027119477917696, 15916161864320707769466880, 11623001542466673060151297, 16180677815966184704606208, 16113531667291591365656577, 16151753323506009357975552, 16101135455520349118038016, 16184808738524254816993280, 15605158969310326114484224, 9275472327800548470358017, 16151688759963324025733120, 14706368797749668272408576, 15919712864987001546407936, 16096422314964781350780928, 16184744174919996850372608, 16030309152679408926457856, 16184744174612133582012417, 16184744174889210508017664, 16184743022249180865298432, 16171314936829669397495808, 16030309095016620196626944, 16171312631026242587721728, 16030309098957269853798400, 15919709879667794471094272, 14590023890589945856786432, 16171314378735159328645120, 14664916230975459163111424, 14590023874827349308473408, 14065055328885002083827712, 14023218115326940457271296, 11689115840613514840702976, 14962422142462951456768000, 15013621087043088037249024],
  [15621687247320985825775618, 15622204764961228785190914, 16180615268096593943857155, 16180615268096593927079938, 16184747340647069799942145, 16100938753066079837292547, 5995060861727087096070145, 13956073031489811927629835, 16143488022809540214947843, 14068673118144901226266627, 14060408976799879347142659, 15920290473779001588514819, 15920291626696108132073473, 15920291626696108136267779, 15919257113274627081306113, 16184808731258683574484993, 16184292222424619707039745, 16101136045632655542224899, 16141938498031382576529409, 10828485863572377664849921, 16184809886638695644168192, 15622202603268594164891649, 15622202603268594166988803, 11424602049583961753092096, 11684986054748182405021698, 16180612097597640764620803, 11424602050384406222405633, 16184745323126796637503488, 16184745321156471804723202, 16180613250483960881938435, 9010439741190780932423680, 16180613250483960865161218, 16184745323034436738023425, 11680337475549470853890049, 16184745325558915418619904, 14064023403669654885040129, 14027868991462617842286594, 16184807317150390284224512, 10829002805262174852775936, 14069186243407842507849728, 14069188550227218844024840, 14069187395155068998320128, 14069187392846094554824705, 11684983754486285624082432, 14069120399585030143444992, 14069185970025275949549568]]

def PC4 : List (List ℕ) := [
  [16184812032876595900317700, 15853729853986476975456512, 15853729817997262360412416, 14830396261531564390760448, 16179645894783845925945345, 16184165327871228545925125, 15515415554589062355517440, 16184746439685256180203521, 15839200857969024347275268, 10685025803275396800643072, 15815313514931533625032964, 16071695568875847594049536, 10647320696810068798603264, 16151108799650235934638081, 15731768213022830318059520, 6857497865945414518407168, 15286408468880919669899520, 16184746460496812002312192, 15853147788781518497906688, 11689048649735160062967808, 13997913627511192377491456, 15470865553309196534022656, 16184811024101067838226432, 11622355597360441334104064, 9124845061874844995092480, 15853728861466128805822464, 15853728861466128807919617, 15853599734011328676823040, 15136104383852691793117440, 16150592313844343062528000, 15136104384376059311161344, 16039026372191025466179584, 14830395664492354601484288, 9166745689351514871136256, 11622355654345929978839040, 15588694045309295789211904, 15853143197124199589216256, 14830390229289717021032448, 14830392208296297800138752, 13440013760656268901580800, 13998876357534707802996737, 13402308654129368254676992, 13402308654190940899540992, 11689112385925990106660864, 13402308727739335274266624],
  [16076345161991388542287872, 16151755433539191275782400, 15816024388213943306305538, 16179645893552392936390659, 16179645895769008344432642, 16184294492300412069117953, 16076860673533214128636160, 15839200857876665370542082, 15515415554589062355517440, 15731508821728384629866752, 16138841714902791733936129, 11684922342139651971645441, 15421280279648934296043520, 11688473338526803259686914, 11689054414043615934316546, 16184811024070283660132352, 9275468582582743629758464, 15853083225423555414065152, 15853147788781518502100993, 14069127282237677678657537, 8569405657371130066370560, 9162356663661489130340352, 16184811024101067838226432, 14821548527672004344037376, 15837200578468228234248192, 15837194818993225488957457, 15853728861466128805822464, 16033925880950192773529600, 15731185148062732898549760, 15119576117448631428579328, 11584587096524997932908544, 10090910417852413652795392, 15740484265332451976937473, 15723956000898707846856705, 6807913543213125722472448, 15853144350041306151649280, 15853727085218286285144066, 14830395718214507771199490, 16183644124522864571514896, 15475512748139190463644160, 16039087443610005605449728, 16039086252086984211726337, 11689112385925990115049474, 15778830116201080314970112],
  [16184812028720441945227272, 16110434738882321531798016, 16180677726070118413271054, 15317076142605289960538114, 16141940770308534103474184, 15567970315524804662526464, 15815442603872646882000898, 15919196333648140661030914, 14675506384384018072211456, 15477709256785302061613064, 16137808695449082482688008, 15609936671222750097997824, 11566900062998414466744832, 15568034896861985641857024, 16179645933205179173208064, 15588695265987113265528832, 11534165228020306857951232, 15832422818554375454326912, 15817056731692344226643968, 9275344066611645345988610, 15589276338117571860529152, 16095906925275258170900480, 14708047451706665909354496, 14976178039815216774021128, 15853726575365956856479872, 11604410376254215789117440, 16184811024101067838226432, 15919841992226303838814208, 16184811019914127561752584, 15905702562893820500115456, 15757012575545464342183944, 14715730234885452749340680, 15757012575853327581184000, 16184806432997904937418752, 10795489682612357727092736, 16143487971950528506659328, 15757010288306189722976256, 14069121521531221885222920, 11423499861506839563010056, 14711661288987478868361216, 14669821443321864628764680, 15757006798368322244837384, 12940096372662905852690432],
  [16143491286283194902512129, 15321208211338245510823943, 16141682476053997945946117, 16141940767845628057255937, 16176030313765509428969476, 16101135457767767528210944, 15577330896338977286062084, 16179452205048593370906628, 15477709254322396015394817, 15609936671222750097997824, 16179452203940285650108417, 16100616645931849140437504, 16100615493045528903582208, 16113339073180110617116673, 16151688718309429814034434, 16100942899707056348004352, 16100938309034904152769024, 15817054425858133253455873, 15916161864320707769466880, 15589272879366254327005185, 15816989862130729967747076, 16184811003658947788832769, 15771087445460660024016896, 15919712858583452310634499, 15770958318344503033921536, 16184811021638161808785409, 15919841989763397809373185, 16184811024101067838226432, 10079677486204103395246080, 9991738352825893931745280, 16143490277476880502260224, 10214678784256932082679808, 16184808738524254816993280, 16184744174889210508017664, 11688599170213089219248130, 9991544662167051609374720, 13539183454826206630871042, 11423499868156685887799297, 13311404220726174191747072, 14064989456769685444132865, 11623001562600925714579458, 16138708015278405521309696],
  [16098812263084665577082884, 16141938432825978356006936, 16067561160720781443891224, 16141940770308533566603264, 16184294455110531308093444, 10828482978185443868217344, 10828547215670154973184004, 15589275162972768297844744, 10526389547742792517713924, 15589146035918183958904848, 10828550695386962339069952, 10828486131936635983560704, 16068078824657763740712976, 16141682516014646935224320, 16114500074129241942327304, 10807889189014946399223808, 15841782286442878977769488, 15609934354243887134965776, 15609936671222750097997824, 15609933219336781025017872, 16180678913529480023670788, 13998944311544643751837704, 15911448721209875012583428, 15910867394845932246863872, 16110433718007768562040848, 15911448721209874979028992, 15911574388527977222668292, 16184811024101067838226432, 16184746460188946601148420, 16184811019914127561752584, 16184746456248296927199248, 16110429160646418494423056, 16114500119723785830072328, 16184807585884225174274048, 16184741869332074302865408, 14975855531473559739260928, 13526271889816554859298816, 16143425499569010700787712, 11411104801359953045684224, 16184805280080798381342720, 15906215624521419644534788],
  [16184812032876595912900624, 16184812028658869294071824, 16184812026473040196927536, 16184812032876596047118480, 16184812028658869428289680, 16143491319501640326709776, 16143491319747930914554368, 16143491319747930918748688, 16143491319717144591073808, 11675623200025340268257792, 16176031376263168256901680, 16143491283974220465308176, 16176031357976090733707824, 16113533807125937092821680, 15841781149965786246357520, 16176031358561033060884992, 16176031358530246737404432, 16176031322571818445840896, 16176031340520246261850640, 16180679397644448806472240, 15841850124942496673833472, 15841850106932496208765440, 15841850124880924024775184, 16072729591748276755915280, 16072729591717490428240400, 15841850124880924033163920, 15806727541712803942392336, 15000843953849142746563072, 15511284308805327138087440, 15832423230814327557866000, 15841849836936418773967504, 16134129095590630662611584, 16101136951674198634275712, 4257454152484997579432448, 13424523752122368353640960, 16096419931272087215555072, 13424523499890002930975248, 13424523752091582057431568, 16101135798757100666250112, 15837198933893493807145616]]

def PC5 : List (List ℕ) := [
  [16184812028720441945227272, 16184812030167399249477664, 16151755451733909700608128, 16151755415990985690185856, 16151755451241328491364608, 16151755433539191275782400, 16151755433262114341388544, 16151755415252113876320512, 10684961352716331610292224, 16151755398011771569570176, 16143491266025792649298432, 16184295483096719016591648, 16114566759527053394969344, 10684959484047941695979520, 15515416228778771839205376, 16184295471798139672858880, 15515415940587978091413504, 15515416084637195473797248, 15817057531459493043388672, 15854245735210507611148544, 15854245879044220708196608, 15854245896777144236773632, 15817057387379489222181120, 15817057387102412289884416, 15817057242991622247956736, 13440467982103713891369216, 13440465675992423800651776, 15515416389822041324278016, 13402694832871482950041856, 15808793093765301020934656, 10684956025604480984170496, 16076344564859800486166816, 3771418915762311037862144, 5357558296026883499380992, 15832483917065450948935680, 13441048334018863335358720, 13441047595147049463595264, 9816125022939355885891584, 15771085507153588906385664],
  [16179646941826760575025184, 16184812030352117349744769, 16184812032876596030341248, 16108885218014028567151360, 16137809729007570821054720, 16184295523549950953652480, 16151755467003927304601856, 16179646941826760709243168, 16179646939579358939971872, 16184295471798137525371136, 16179646903590144209584416, 16141941727732438369567488, 10684961352716469049769984, 14068093242494327088746752, 15515416514229584743383168, 15515416514475875331227648, 16184295471798139672858880, 16076861615132974541455616, 16076861617103299244212224, 16076861617072512929120385, 15854246344841328840413440, 16076861617103299260989696, 15817057673569173936029952, 16076861616579931711488256, 16067563937154734579794208, 13412579959290132267417600, 16071696115918034582913312, 13374810268778434721366272, 16076861330636537614844160, 16039091208623829570568192, 16071695985353225679159584, 15834486569576317099065600, 15439940961109743350859776, 13441048025201368862179328, 13922954532673720655429888, 13922950767382957190693120, 11301088001656310270029824, 15779349938659725106761984],
  [16114566829011791276671104, 16151238958693231374631168, 16114566811771448986698112, 16151755467496508924887298, 16151755467527295242076416, 16151238958446940770009216, 16184812032876596030341248, 16184295523549950953652480, 16179646928557854280384768, 16184811981371073206681728, 16068081016674914574270848, 16151755398011771569570176, 15771088188858072339333376, 15589277079236787509922048, 15513867057458452770078720, 15854245822889971435964672, 16067564453841637908431106, 15854246327385488684486912, 15853729818797715421661312, 15853729800787714954496128, 16184811998826921963030784, 15816024709592413041082496, 6415369243835094735667200, 16076861617103299244212224, 16076861617072512920731776, 13923470733151947534123392, 16076345107745867844043008, 16179646615399350495351296, 16151755129739730493639040, 16076861187326192035840000, 16076861187264619386781824, 13439954462160197555128448, 13923401578690956834717824, 13918306529579520164511744, 15740420011316025286479872, 16076856434102240790724608, 16108881557027335247643136],
  [16184812028720441945227272, 16184812032661091650633760, 16184812028658869333917736, 16180679961988580711071776, 16176031380757972175028736, 16184812030167399249477664, 16184812027919997480206368, 16110434738882321533895176, 16143491266025792649298432, 16184811972227534520582432, 16184811991930782884036896, 15317076917558642003156992, 15614586003732027869765640, 15614585861899425924784136, 15614585715541234119876608, 11415756838047203750584352, 15916227164580147038789664, 15916227164580147040886824, 15916227164025993172099104, 15920358944783676123123744, 15920359088617389220171808, 15916227019915203117588512, 14985995008325957374189824, 16176030823833344134881568, 16176030963449330587934976, 15614586149012698656944160, 15841849659145388541616640, 15279887795482321624260608, 16184295161410403094762016, 16176030769834126928257312, 15321208521387311871586304, 10807890050537552947978752, 15622849966177711827202304, 15832483917065450948935680, 16183711816664176797029152, 12862623135483353852027392],
  [16179646940379804375974176, 16137809724759058965070144, 16184295524073318891127040, 16184812032661091650633760, 10829001544282738178265088, 16184812032384014703656992, 16114566815465806982283520, 8110679684431751901347840, 10829001114259341980078080, 16184295501106719492145440, 9274826699023807760306208, 15622850152958349094686720, 15622850009155422312730624, 15622850008878345378336768, 11424020977698977727123488, 15019051560929719759159296, 15920359237222982815322144, 12638848213145427809140736, 13242130387005730684276736, 13242713021911639934373920, 15920358944783676123123744, 15018535069305220613816352, 13534921141679629103407136, 16071696404108828573974560, 12638848212375769803915296, 8110678533515752485425152, 10829577433196627067277312, 16184295194905925302358528, 10829001251104559167701024, 15019050873717351776284672, 12941067129328424736264224, 15853144280279629831487488, 13922951920300063761514496, 14977726724034316177773056, 13176660644516923835568128],
  [16184812030906271067537416, 16184812030937057388920840, 16184812028720441945227272, 16184812030906271063343120, 16184812028658869294071824, 16101137601789036769313280, 16138842744674587397587472, 16180679938067605720400384, 16180679938036819396919824, 15920359098068791170435072, 15920358953927214809221120, 13540221818385701862901776, 13540221820602317300303888, 10526778020218016631881728, 15916227165072728239644672, 10828997514137206658238464, 10828997658217210357811200, 15916227162825326455693312, 15916227162825326457790472, 15916226874634532707901440, 10828997658309569337622528, 10828996361281672741650432, 15622849860303538146521088, 15622849716469825043181568, 5976788429878277738340352, 10812472683517858514477056, 10828996645193167246723088, 10510250879793026906988544, 13536086163230517591547904, 10807890086249692744647168, 8108933432293166249156608, 12638845615241335363608576, 10807821780752010335756808, 15837198717742706162163720],
  [16184812032876595900317700, 16184812032599518968020996, 11424602054570526157834240, 16184812032599518984798228, 16113533761531387685372160, 16151238924366477824884996, 13540220403692473212276740, 13540217665187240415924228, 16151238958169865450426368, 16151238958139079126945796, 15920358953927214809221120, 15920359097483850982361092, 15622849719486885081913344, 15920359097299133026799616, 15920358953188342995357696, 15920359097237560377741316, 15622849721457209801447424, 15622849721426423473772544, 15622849721149346530990080, 15920358809877997579939840, 10829001258585636280991744, 15920358809354630030438400, 10526779170641446960107520, 15513866323204553400406016, 11424600363446880153245696, 15589276613747536188950528, 4176367475812237264816128, 13540216947003833047977984, 10829577433719994592526336, 10829579883141630247571456, 10829579882587476380880896, 12638843588208095258560512, 10682955759742070228668416],
  [16184812032661091619176450, 16180679960233760123781136, 16180679957986358354509840, 16184811981432645857837120, 16151238924428050473943296, 16180679920088391570424320, 16180679920026818921366032, 15916227171229993355184128, 8998495495397962242072576, 13536089747713190923339792, 15920358953927214809221120, 16076345105713970488033344, 15920359097576209961193472, 15920359097576209963290626, 15920358953188342995357696, 15916227018745322739343360, 15916226874634532707901440, 12630003143195805768220672, 10829001258585636280991744, 10812472687704792347181056, 10770636746976710232121344, 15589276647243060548225024, 15816024370203942692339712, 10812468072157286947364864, 16175514418626049989419264, 10812469231508735545835520, 13540217090837546142928896, 10795493687328237761331264, 15317076451792322325143552, 12941067852406853381132288, 10807819722655350549127680, 14716824110407819828674560]]

def PC6 : List (List ℕ) := [
  [16151238958169863437156608, 16184812032876595912900624, 16151238907218494473896000, 16151238906418050008875264, 16176031358561030913393152, 10817182518730371245547520, 14035036692876838234492928, 15920359241871717952391168, 15614586152029758695677952, 15920359098038004840663040, 16176031376293956576878592, 15919196664755338004795392, 15920359097576209961193472, 15920359097299133026799616, 15816024655901046184361984, 15916227162825326455693312, 15916227018745322739343360, 10795429319278857282387968, 15920358809877997579939840, 15614586149012698654846976, 12638848213145427809140736, 15816024082013148944547840, 10817185970739481338454016, 15589276613747536197339137, 10812472975895592522743808, 13539635874565511197102080, 10829578586637101154959360, 8713379923097741178179584, 12941065978627933449752576, 10807824334292999046439424, 14985473141624499313065984],
  [16184812032661091619176450, 16180679945948905087172674, 16184811981432645857837120, 16184811998919278792278272, 16184811980632201392816384, 13540221970901158781257728, 15853729870272451779235840, 13540221682956655638087680, 15915194370051324262748416, 13242712448516325910779904, 10829001258554843516176384, 10829001114444053484734464, 15816024709376908778815744, 13242712737907786207203328, 13242712593796996175761408, 15816024709623199349882880, 15019051560929719759159296, 16076861617103299244212224, 15589276935433860727982080, 15589276935403074398210048, 16067564243601818524860672, 16184294880177318908662016, 10828997514198779304083456, 16076861187326192035840000, 13402313646717413194481664, 15321208510827602181638144, 15014919095422575236370432, 15589793121811941914857472, 16076855173094345133277184, 15853144732930837387034880],
  [16180679946441486294319168, 16184811999411859997327424, 16184295490085214924833024, 16184295471798137525371136, 13440018516281690981142528, 13540221970901158781257728, 13540221827098231999301632, 13540221827067445669529600, 11415756838816861885833216, 10812469229045840231860224, 14068093188495111993954560, 15916227165072728239644672, 15816024709623199349882880, 15920359097576209961193472, 15916227020992724510711808, 15018535069828588014419968, 16175514598726056775000320, 15622849865321709482029056, 16076861617103299244212224, 16068080878782962294865920, 16184295024011032005710080, 10828997658309569337622528, 16076861331406195752189952, 13531373020119684801110016, 15589793122581600056395776, 15014919347624154499141632, 15589793122089018847154176, 10812472877779572908622336, 16101134948192489016934400],
  [16180679960233760123781136, 16138842722508432457335296, 16138842722477646133854736, 15799496442695754287423488, 15279888271869940804364288, 15577397642077957859057664, 16184812032876598043609088, 14948806386558241886724096, 15837201587336117416364032, 14018508388451648654025232, 15853729870241659011205120, 16176031376293956576878592, 15916227432759831251918848, 15841850093417305724690944, 10526780283136657759143936, 10619816727496957424041984, 12941070251339052744718336, 15920358776382477482078208, 16176030818168658032861184, 16138842398605501056164352, 16137809273739387665916160, 10812474110802964908081152, 15837200867859681301785088, 10795493738802974127292417, 14716828807015855767420928, 15317076489721077584390144, 10770635698240400590381568, 12937000339704702846377984],
  [16068081034438624415842560, 16151755451241328491364608, 15816024723384686916669442, 15816024673911061713260800, 14069126276171344090499072, 15589793856065815514714112, 14944674322320079435354112, 11324851285992083491459072, 15853729869749084252801025, 15853729870026161174611968, 14985995029045171651096576, 15816024709623199349882880, 15854246327385488684486912, 13923470733490597104992256, 14565750528901346577352704, 13923470732690152642068736, 10644609151008657674080256, 15920359097576209961193472, 10796526612114158666256384, 16076861205336192503005184, 16076861043215402004398080, 13439954261464141105530880, 15854245663108933246535680, 13175502263084002003992576, 12873409066125255666305024, 16039086725611320483790848, 16113528866197757606641664],
  [16184812032599518968020996, 13536089156954939157645312, 15837201587582416610926592, 15464282188823030776471560, 15915194419555735758180352, 14911101214117833203525632, 14069126276171344090499072, 14069126275617190232197124, 15915194421526060595159040, 15920359509866690679672832, 15919843000786336207603712, 15766439875345333344018432, 10812474522602779981119488, 16176031090812359528161284, 15622333467318426284337156, 15613036595941942170232832, 16100620962667242251624448, 16184811476967914941188096, 10829002249074217946447876, 10828485740578803656163328, 15622849721426423473772544, 10828550432500606234001416, 14947773217667680900753408, 16180679246452803749554176, 10828997514198779304083456, 16179643084577242637017088],
  [13536089156954939174422529, 15920359503432348667480066, 13540221229843790660896768, 15920359509343323178403848, 10812472205469987519866880, 10812473802171977283209216, 14069126276171344090499072, 12939520994279195712432128, 10829001796176584514801664, 13241679123754875277543424, 13242711566303654899095552, 12270642515715354236299264, 16176031090135060365451265, 14055697042298743258357760, 15613036595972728630028288, 13234444562077469529677824, 16184811621109491302402048, 10829002249412867523608576, 16176031108606853564604416, 15622849721426423482161153, 15920358807138014670628872, 14947773217452177024362496, 15920358809570134343034881, 10828996361281672741650432, 16101133959643575118741504],
  [16184812032599518968020996, 16184812028720441945227272, 16180679957986358354509840, 16151755433262114341388544, 15853729458474552265802752, 15853729314394548559938560, 11622355927358781737992192, 16143491302015007264342528, 9242283219530685670883328, 6824443075950583482941440, 15853729515090605015842816, 11622356992811937345044480, 11622355857935617564868608, 11622355839925617097703424, 15614585715541234119876608, 11684916898347489958297600, 9275919702492450000338944, 3730940850994879958368256, 6526415986636462860271616, 13364540464050674390810624, 10795489147699675937112064, 10795487850671779341139968, 13382228146954872485068800, 6590073201016205089177600],
  [16184812030906271067537416, 16184812030937057388920840, 13440019490822552270405888, 15853729458443765944419328, 15853729458443765946516481, 15853729314394548559938560, 13440019112520183571288064, 13440018968409393539846144, 16180679958047931272004096, 15816024388213943172087808, 16151755444560695874552576, 16151755413589652334969600, 15853729226899811268050944, 15614586149813142985646080, 15916227162825326455693312, 15853729384833661504864264, 15321208987184417889857536, 16180679794233892755481088, 13364540716252253473226752, 10795489003588885903572992, 16076861322755238266946048, 15837198087269548827099136, 15568034585058050662744064]]

def PC7 : List (List ℕ) := [
  [16184812032876595900317700, 15853729743648288235585792, 15853729870272445336781824, 16151755451518405438341376, 11622359365360126565351424, 15589277346708377669996544, 16151755451241328491364608, 16151755433262114341388544, 16039027380997608285143040, 1872223113791298371321856, 15513866357469735899120640, 11622359332110894941863936, 15589276790553403962953728, 11689050130095483742453760, 15816024226123938975989760, 4440820503286881983135744, 6807914792737189504090624, 13998877549057729196720128, 10795493738802974123098112, 12873408778241912857428992, 2023039016985260956581888, 8714021091890547532103680],
  [11622360248311944134525184, 15837201587274544765207552, 16151755451456832795574530, 15853729870272445336781824, 16076345161991388542287872, 14069127284731232846348544, 16151755433539191275782400, 15799496426933155591634944, 10619816724941709580960768, 16110434709081158615827200, 15853729800787708507865088, 15287119521678394717650944, 15916227018745322739343360, 15853729388774311178813442, 15853729515090605015842816, 16138842398605501056164352, 16151238793894030238290688, 2023107845142390575726592, 16110434399216791420158464, 15853725931469948800090112, 16039086725611320483790848],
  [16184812017113997233881152, 15919842733037654101722112, 13539188953017526784102400, 16184812017144783542681664, 15919842733068440410522624, 15315527539077104818724864, 16180679922335793341792768, 15915194145157198720802816, 15915194003324596775821312, 15915194001077195004452864, 15249414534417752638111744, 10526391789262189630586880, 16143490998369478103795264, 14972049216853752946893312, 12934871321457290925580288, 16176030890547309470294528, 8089826070033558383099904, 10828549025165030221414400, 15589727407476415077109760, 15319592530471548610560000],
  [16184812032661091619176450, 16184812032599518968020996, 16184812032876595912900624, 11688472496120301598343168, 16184812028658869294071824, 16143491302015007264342528, 11539717952156206968864768, 16143491266025792649298432, 11683759353255768002658304, 15315527388809048616869888, 14069121685006473247129600, 14934860198311836948375040, 4356433569211980395577856, 14069121684267601433329664, 14023090047137237564654080, 14064990760878299479801856, 14064989605713791146000384, 8713504583549064873836544, 8104540808080828711305216],
  [16184812032876595900317700, 16184812032599518986895377, 16184812032876595912900624, 16184812030906271063343120, 16170672603544647297662992, 16180679955554238782767632, 16184812026473040310174208, 16180679955800529374806544, 14036068573913688477597712, 14069122837954366139334656, 15915193861368849541111824, 4407761669816633683869712, 14069122837461784930156544, 11689051279287444966735872, 14023091289457834076667920, 11689051277070829491585024, 6295726587154524993028096, 14023088855367792894222336],
  [11688472496120301598343168, 16180679962234872355881472, 16184812030937057393115152, 11418791330187853110181888, 11537974701345753547538432, 16143491321995332815946240, 16184812026473040310174208, 15320176114396738541854720, 15315527388809048616869888, 11423504200377634792935424, 11539717952156206968864768, 14068540611829279582453760, 15277822225450591148061184, 9275342086742764511559680, 14064991911517217955774464, 10177165156389173395210240, 15911057051079943257333760],
  [16184812032661091619176450, 16184812028720441945227272, 16110434738882321531798016, 16143491302015007266439688, 16143491286283194887832072, 16143491266025792649298432, 16184811477029487592342528, 10493336358789740787400704, 16143490998369478099600896, 15915194145157198720802816, 16151755021371864460038276, 16138842416615501521232384, 16114566332212854359343104, 16114566332151281710284928, 14934859045671815896629760, 10828545713079763453607936],
  [16184812030937057388920840, 16170672603575433606463488, 16180679955492666131612168, 16151755463340354695070208, 16180679955800529370612224, 15919842445154723592930304, 11622355926896986858586112, 15915194003324596775821312, 11622357010821937824792576, 14069122835245169505337352, 14064991915981235219070984, 15589277135883618100461568, 11689051274823427707633664, 15766438106393851975966720, 12940097093309214957240320],
  [15766439875345333344018432, 16143491302015007264342528, 16143491286283194885734912, 16143491284035793114366464, 16184811764943204409934848, 11622940438044739020914688, 11261772314571966027145216, 15915194001077195004452864, 14069123990071028243103744, 15799495950514750102708736, 14023088981714868233306112, 14023087826550359899504640, 11621842394700392723648512, 14669821912012745643917312],
  [16184812032599518968020996, 16184812028720441945227272, 11679627282583248473030656, 14901803962991946995081216, 10505732838773100702072832, 16184811621109491298206720, 4397756612742329263063040, 12922477404868741864361984, 14068541764746386144886784, 14027804432568666858717184, 11679624988601762126757888, 14976176070106086988840960, 15232367089297063974027264],
  [16184812030906271067537416, 16184812030937057388920840, 16114566698631702471771144, 15315527611732849290387520, 16184811476967914951672833, 16184811621109491298206720, 16110434492807239543316496, 16184294967394979259879424, 15613036335397234320351232, 15613036189039042517540864, 14976179814492943972041729, 5974139589141398383763472],
  [16184812032876595900317700, 13994746713809678703329284, 13998879937368509609213952, 16184811764696913809507329, 14069123990594395794636800, 13998879908306218264297472, 14068542918156073977380864, 14068542917909783347593220, 14068542917909783339204608, 6295726584632245318910016, 16114498636561764292050944],
  [16114566702818642733564928, 15779352582404664761270272, 13224118128027395397267456, 15778836089333190999674880, 15277822226189463834353664, 15915194008958494352347136, 15911061932652085836259328, 15911061786293894033448960, 14976179814000362773282817, 8089820887032467712638976],
  [16151755451733909700608128, 16143491286283194902512129, 16143491302015007264342528, 13539189221228132639506440, 15497338444708178154234368, 15766439665967524634181632, 16072729546400001981169792, 11324333306279605075185664, 16072723928511308410388480],
  [10526780017542597507547140, 16143491304262409048293888, 15622850152958349094686720, 15920359237931068462997508, 14947773359561855354281984, 16180679955800531383885824, 10526775282667158865182720, 14065055324482557463232512],
  [16184812032599518968020996, 14069125008729107456983112, 13526276500376673379811330, 14036068402464779034296328, 11411172822884299919458308, 16184806432936332286296064, 16184292224887524180492304],
  [16180679836103298611421312, 15277822107723681924911104, 13223537759764561025695744, 15613036477229836265332736, 16184743022249180865298432, 13223532151419493094260736],
  [16184811972720116323320325, 16184812030167399815709185, 15916227313093398763667968, 11683754757965649801379848, 9275343219433259059642432],
  [16151238942899846361645090, 16184812032661091650633760, 16183712760603713766294530, 14068026404642488594857994],
  [16184812032599518968020996, 15128485420942297771024384, 11248855407303183418523648],
  [10510250744363972088038400, 13225083716038010759021568],
  [16151690746266268270071816],
  []]

/-! ### The classification of the graphs with at most 7 edges -/

theorem lvl0 : levelB (T1.map Prod.fst) T0 = true := by decide +kernel
theorem lvl1 : levelB (T2.map Prod.fst) T1 = true := by decide +kernel
theorem lvl2 : levelB (T3.map Prod.fst) T2 = true := by decide +kernel
theorem lvl3 : levelB (T4.map Prod.fst) T3 = true := by decide +kernel
theorem lvl4 : levelB (T5.map Prod.fst) T4 = true := by decide +kernel
theorem lvl5 : levelB (T6.map Prod.fst) T5 = true := by decide +kernel
theorem lvl6 : levelB L7 T6 = true := by decide +kernel

theorem cls0 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 0) :
    ∃ r ∈ T0.map Prod.fst, Rep r G := by
  rw [Set.ncard_eq_zero, SimpleGraph.edgeSet_eq_empty] at hG
  subst hG
  refine ⟨0, by decide +kernel, Equiv.refl _, fun x y => ?_⟩
  rw [adjB_zero]
  simp

theorem cls1 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 1) :
    ∃ r ∈ T1.map Prod.fst, Rep r G := level_step lvl0 cls0 G hG
theorem cls2 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 2) :
    ∃ r ∈ T2.map Prod.fst, Rep r G := level_step lvl1 cls1 G hG
theorem cls3 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 3) :
    ∃ r ∈ T3.map Prod.fst, Rep r G := level_step lvl2 cls2 G hG
theorem cls4 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 4) :
    ∃ r ∈ T4.map Prod.fst, Rep r G := level_step lvl3 cls3 G hG
theorem cls5 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 5) :
    ∃ r ∈ T5.map Prod.fst, Rep r G := level_step lvl4 cls4 G hG
theorem cls6 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 6) :
    ∃ r ∈ T6.map Prod.fst, Rep r G := level_step lvl5 cls5 G hG
theorem cls7 (G : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 7) :
    ∃ r ∈ L7, Rep r G := level_step lvl6 cls6 G hG

/-! ### Any two graphs with 14 edges are 2-equidecomposable -/

theorem pc0 : chunkB (L7.map cm) PC0 = true := by decide +kernel
theorem pc1 : chunkB ((L7.map cm).drop PC0.length) PC1 = true := by decide +kernel
theorem pc2 : chunkB (((L7.map cm).drop PC0.length).drop PC1.length) PC2 = true := by decide +kernel
theorem pc3 : chunkB ((((L7.map cm).drop PC0.length).drop PC1.length).drop PC2.length) PC3 = true := by decide +kernel
theorem pc4 : chunkB (((((L7.map cm).drop PC0.length).drop PC1.length).drop PC2.length).drop PC3.length) PC4 = true := by decide +kernel
theorem pc5 : chunkB ((((((L7.map cm).drop PC0.length).drop PC1.length).drop PC2.length).drop PC3.length).drop PC4.length) PC5 = true := by decide +kernel
theorem pc6 : chunkB (((((((L7.map cm).drop PC0.length).drop PC1.length).drop PC2.length).drop PC3.length).drop PC4.length).drop PC5.length) PC6 = true := by decide +kernel
theorem pc7 : pairsB ((((((((L7.map cm).drop PC0.length).drop PC1.length).drop PC2.length).drop PC3.length).drop PC4.length).drop PC5.length).drop PC6.length) PC7 = true := by decide +kernel

theorem pairs_ok : pairsB (L7.map cm) (PC0 ++ (PC1 ++ (PC2 ++ (PC3 ++ (PC4 ++ (PC5 ++ (PC6 ++ PC7))))))) = true := by
  rw [pairsB_append, pc0, pairsB_append, pc1, pairsB_append, pc2, pairsB_append, pc3, pairsB_append, pc4, pairsB_append, pc5, pairsB_append, pc6, pc7]
  rfl

theorem pairs_all : ∀ g ∈ L7.map cm, ∀ h ∈ L7.map cm, Equidecomp 2 (toSG g) (toSG h) := by
  have hp := pairsB_sound _ _ pairs_ok
  have hs : Std.Symm (fun g h : ℕ => Equidecomp 2 (toSG g) (toSG h)) :=
    ⟨fun _ _ h => equidecomp_symm h⟩
  intro g hg h hh
  exact @List.Pairwise.forall_of_forall ℕ (fun g h : ℕ => Equidecomp 2 (toSG g) (toSG h)) _ hs
    (fun x _ => equidecomp_two_self _) hp g hg h hh

theorem all14 (G H : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = 14) (hH : H.edgeSet.ncard = 14) :
    Equidecomp 2 G H := by
  have hGc : Gᶜ.edgeSet.ncard = 7 := by have := ncard_compl G; omega
  have hHc : Hᶜ.edgeSet.ncard = 7 := by have := ncard_compl H; omega
  obtain ⟨r, hr, hrep⟩ := cls7 Gᶜ hGc
  obtain ⟨r', hr', hrep'⟩ := cls7 Hᶜ hHc
  obtain ⟨θ, hθ⟩ := rep_compl hrep
  obtain ⟨η, hη⟩ := rep_compl hrep'
  exact equidecomp_transport
    (pairs_all (cm r) (List.mem_map_of_mem hr) (cm r') (List.mem_map_of_mem hr')) θ hθ η hη

/-! ### The three values of `f 7` -/

theorem f14_le : f 7 14 ≤ 2 := by
  unfold f
  apply csSup_le'
  rintro e ⟨G, H, hG, hH, rfl⟩
  exact Nat.sInf_le (all14 G H hG hH)

theorem f_ge {m : ℕ} (G H : SimpleGraph (Fin 7)) (hG : G.edgeSet.ncard = m)
    (hH : H.edgeSet.ncard = m) (h2 : ¬ Equidecomp 2 G H) : 3 ≤ f 7 m := by
  unfold f
  refine le_csSup_of_le ?_ ⟨G, H, hG, hH, rfl⟩ ?_
  · apply Set.Finite.bddAbove
    refine Set.Finite.subset
      (Set.finite_range (fun p : SimpleGraph (Fin 7) × SimpleGraph (Fin 7) => eps p.1 p.2)) ?_
    rintro e ⟨G, H, -, -, rfl⟩
    exact ⟨(G, H), rfl⟩
  · unfold eps
    refine le_csInf (exists_equidecomp m G H hG hH) ?_
    intro r hr
    by_contra hlt
    exact h2 (equidecomp_mono (by omega) hr)

theorem f3_ge : 3 ≤ f 7 3 :=
  f_ge (toSG 11) (toSG 16417) (ncard_eq (by decide)) (ncard_eq (by decide)) not_two_b

theorem f15_ge : 3 ≤ f 7 15 :=
  f_ge (toSG 32767) (toSG 507851) (ncard_eq (by decide)) (ncard_eq (by decide)) not_two_c

end Mo96576

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96576.main) := by
  intro h
  obtain ⟨k, hk, hmono, hanti⟩ := h 7
  have hc : Nat.choose 7 2 = 21 := by decide
  rw [hc] at hk hanti
  have h14 := Mo96576.f14_le
  have h3 := Mo96576.f3_ge
  have h15 := Mo96576.f15_ge
  rcases Nat.lt_or_ge k 14 with hlt | hge
  · have := hanti (a := 14) (b := 15) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    omega
  · have := hmono (a := 3) (b := 14) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    omega
