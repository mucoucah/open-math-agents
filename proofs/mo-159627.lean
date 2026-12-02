import OMAStatements.S_mo_159627

-- Problem: mo-159627 (https://mathoverflow.net/questions/159627)
-- Credit: @mucoucah; first counterexample found by computation: {status: COUNTEREXAMPLE, n: 9, detail: |V|=9 (index = number of vertices; Lean n = 2 subgraphs). G = K5 on {a,b,c,d,e} union K33 with parts {a,b,x},{u,v,w}: V=9, E=19, c=1. H1 = K5 (genus 1, exhaustiv

/-!
# Disproof of mo-159627

The statement is false. Following the MathOverflow answer of Arnaud
(https://mathoverflow.net/a/159943), take `G` to be `K₅` and `K₃,₃` glued along two vertices
(adjacent in `K₅`, on the same side of `K₃,₃`). The two subgraphs are edge-disjoint, share two
vertices and both have genus `1`, while `G` embeds in the torus.

Vertices of `G` are `Fin 9`: `K₅` lives on `{0,1,2,3,4}` and `K₃,₃` on `{3,..,8}` with sides
`{3,4,5}` and `{6,7,8}`.

* `genus G ≤ 1`: an explicit rotation system with `10` faces (`9 - 19 + 10 = 2 - 2`).
* `1 ≤ genus K₅` and `1 ≤ genus K₃,₃`: the defining set is nonempty (explicit toroidal rotation
  systems, the restrictions of the one of `G`) and does not contain `0`, because every face has
  length at least `3` (at least `4` in the bipartite case), so there are too few faces.

Explicit rotation systems are checked through local certificates (tables `nxt`, `prv`, `rpos`,
`fpos`, `lab`) verified by kernel computation.
-/

namespace OMA.D159627

open SimpleGraph OMA.S_mo_159627

/-! ## The genus as an infimum -/

/-- The set of naturals whose infimum is the genus. -/
def gset {V : Type} [Finite V] (G : SimpleGraph V) : Set ℕ :=
  {g : ℕ | ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g : ℤ)}

theorem genus_eq {V : Type} [Finite V] (G : SimpleGraph V) : genus G = sInf (gset G) := rfl

theorem genus_le_of_mem {V : Type} [Finite V] (G : SimpleGraph V) {g : ℕ} (h : g ∈ gset G) :
    genus G ≤ g := by
  rw [genus_eq]
  exact Nat.sInf_le h

theorem one_le_genus {V : Type} [Finite V] (G : SimpleGraph V) (hne : (gset G).Nonempty)
    (h0 : 0 ∉ gset G) : 1 ≤ genus G := by
  rw [genus_eq]
  have hmem := Nat.sInf_mem hne
  rcases Nat.eq_zero_or_pos (sInf (gset G)) with h | h
  · rw [h] at hmem
    exact absurd hmem h0
  · exact h

/-! ## Cycles of a permutation -/

/-- A function invariant under a permutation is constant on its cycles. -/
theorem sameCycle_inv {α β : Type*} (f : Equiv.Perm α) (g : α → β) (hg : ∀ x, g (f x) = g x)
    {x y : α} (h : f.SameCycle x y) : g x = g y := by
  obtain ⟨i, rfl⟩ := h
  have key : ∀ n : ℕ, ∀ z, g ((f ^ n) z) = g z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [zpow_natCast]
    exact (key n x).symm
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def]
    have h1 := key n ((f ^ n).symm x)
    rw [Equiv.apply_symm_apply] at h1
    exact h1

/-- A local certificate that the cycles of `f` are exactly the fibres of `lab`: `lab` is
invariant, every point with nonzero `pos` has a predecessor of smaller `pos`, and a fibre of `lab`
has at most one point of `pos` zero. -/
theorem sameCycle_iff_of_cert {α β : Type*} (f : Equiv.Perm α) (lab : α → β) (pos : α → ℕ)
    (h1 : ∀ x, lab (f x) = lab x)
    (h2 : ∀ x, pos x ≠ 0 → ∃ y, f y = x ∧ pos y < pos x)
    (h3 : ∀ x y, pos x = 0 → pos y = 0 → lab x = lab y → x = y)
    (x y : α) : f.SameCycle x y ↔ lab x = lab y := by
  constructor
  · exact sameCycle_inv f lab h1
  · have root : ∀ n : ℕ, ∀ x, pos x = n → ∃ r, pos r = 0 ∧ f.SameCycle r x := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hx
        by_cases h0 : pos x = 0
        · exact ⟨x, h0, Equiv.Perm.SameCycle.refl f x⟩
        · obtain ⟨y, hy, hlt⟩ := h2 x h0
          obtain ⟨r, hr0, hr⟩ := ih (pos y) (hx ▸ hlt) y rfl
          refine ⟨r, hr0, hr.trans ?_⟩
          exact ⟨1, by simpa using hy⟩
    intro hxy
    obtain ⟨r, hr0, hr⟩ := root _ x rfl
    obtain ⟨r', hr0', hr'⟩ := root _ y rfl
    have hlr : lab r = lab x := sameCycle_inv f lab h1 hr
    have hlr' : lab r' = lab y := sameCycle_inv f lab h1 hr'
    have hrr : r = r' := h3 r r' hr0 hr0' (by rw [hlr, hlr', hxy])
    subst hrr
    exact hr.symm.trans hr'

/-- Counting cycles through a surjective labelling whose fibres are the cycles. -/
theorem card_quot_of_cert {α : Type*} (f : Equiv.Perm α) (F : ℕ) (lab : α → Fin F)
    (hiff : ∀ x y, f.SameCycle x y ↔ lab x = lab y) (hsurj : Function.Surjective lab) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = F := by
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = Nat.card (Fin F) := by
    apply Nat.card_eq_of_bijective
      (Quotient.lift lab (fun a b hab => (hiff a b).1 hab))
    constructor
    · intro q q'
      induction q using Quotient.inductionOn with
      | _ a =>
        induction q' using Quotient.inductionOn with
        | _ b =>
          intro h
          exact Quotient.sound ((hiff a b).2 h)
    · intro i
      obtain ⟨x, hx⟩ := hsurj i
      exact ⟨Quotient.mk _ x, hx⟩
  rw [hcard, Nat.card_fin]

/-- If no point returns to itself in fewer than `k` steps, then every cycle has at least `k`
points, so there are at most `card / k` cycles. -/
theorem mul_card_quot_le {α : Type*} [Finite α] (f : Equiv.Perm α) (k : ℕ)
    (hk : ∀ x : α, ∀ j : ℕ, 0 < j → j < k → (f ^ j) x ≠ x) :
    k * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ Nat.card α := by
  have hinj : Function.Injective
      (fun p : Quotient (Equiv.Perm.SameCycle.setoid f) × Fin k => (f ^ (p.2 : ℕ)) p.1.out) := by
    rintro ⟨q, i⟩ ⟨q', j⟩ h
    have h' : (f ^ (i : ℕ)) q.out = (f ^ (j : ℕ)) q'.out := h
    have hq : q = q' := by
      have hs : f.SameCycle q.out q'.out := by
        refine ⟨-(j : ℤ) + (i : ℤ), ?_⟩
        rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, zpow_neg, zpow_natCast, h',
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      have hs' := Quotient.sound (s := Equiv.Perm.SameCycle.setoid f) hs
      rwa [Quotient.out_eq, Quotient.out_eq] at hs'
    subst hq
    have aux : ∀ a b : ℕ, a < b → b < k → (f ^ a) q.out = (f ^ b) q.out → False := by
      intro a b hab hbk he
      have hfix : (f ^ (b - a)) q.out = q.out := by
        apply (f ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
        exact he.symm
      exact hk q.out _ (Nat.sub_pos_of_lt hab) (by omega) hfix
    have hij : (i : ℕ) = j := by
      rcases Nat.lt_trichotomy (i : ℕ) j with hlt | heq | hgt
      · exact (aux _ _ hlt j.2 h').elim
      · exact heq
      · exact (aux _ _ hgt i.2 h'.symm).elim
    exact Prod.ext rfl (Fin.ext hij)
  have hle := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod, Nat.card_fin, mul_comm] at hle

/-! ## Faces of a rotation system -/

theorem rot_fst {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart} (h : IsRotation G σ)
    (d : G.Dart) : (σ d).fst = d.fst :=
  ((h d (σ d)).1 ⟨1, by simp⟩).symm

theorem face_fst {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart} (h : IsRotation G σ)
    (d : G.Dart) : (facePerm G σ d).fst = d.snd := by
  have h1 : facePerm G σ d = σ d.symm := rfl
  rw [h1, rot_fst h]
  rfl

/-- No face of length two when every vertex has at least two neighbours. -/
theorem face_sq_ne {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart} (h : IsRotation G σ)
    (hdeg : ∀ v, ∃ w w', w ≠ w' ∧ G.Adj v w ∧ G.Adj v w') (d : G.Dart) :
    facePerm G σ (facePerm G σ d) ≠ d := by
  intro heq
  have h1 : (facePerm G σ d).fst = d.snd := face_fst h d
  have h2 : (facePerm G σ d).snd = d.fst := by
    rw [← face_fst h (facePerm G σ d), heq]
  have h3 : facePerm G σ d = d.symm := by
    apply Dart.ext
    exact Prod.ext h1 h2
  have h4 : σ d.symm = d.symm := h3
  obtain ⟨w, w', hne, hw, hw'⟩ := hdeg d.symm.fst
  have fix : ∀ t : G.Dart, t.fst = d.symm.fst → t = d.symm := by
    intro t ht
    obtain ⟨i, hi⟩ := (h d.symm t).2 ht.symm
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self h4] at hi
    exact hi.symm
  have e1 := fix ⟨(d.symm.fst, w), hw⟩ rfl
  have e2 := fix ⟨(d.symm.fst, w'), hw'⟩ rfl
  have e3 : (⟨(d.symm.fst, w), hw⟩ : G.Dart) = ⟨(d.symm.fst, w'), hw'⟩ := e1.trans e2.symm
  exact hne (congrArg (fun t : G.Dart => t.snd) e3)

/-- No face of length three in a bipartite graph. -/
theorem face_cube_ne {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart} (h : IsRotation G σ)
    (c : V → Bool) (hc : ∀ v w, G.Adj v w → c v ≠ c w) (d : G.Dart) :
    facePerm G σ (facePerm G σ (facePerm G σ d)) ≠ d := by
  intro heq
  have step : ∀ t : G.Dart, c (facePerm G σ t).fst = !c t.fst := by
    intro t
    rw [face_fst h t]
    have := hc t.fst t.snd t.adj
    revert this
    cases c t.fst <;> cases c t.snd <;> simp
  have h3 := step (facePerm G σ (facePerm G σ d))
  rw [heq, step, step] at h3
  revert h3
  cases c d.fst <;> simp

/-- The number of darts is twice the number of edges. -/
theorem card_dart {V : Type} [Finite V] (G : SimpleGraph V) :
    Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
  rfl

/-- Face counting: if every face has length at least `k`, and `k * (2 + E) > 2 * E + k * V`,
then no rotation system satisfies Euler's formula with `g = 0`. -/
theorem zero_notMem_gset {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) (k n E : ℕ)
    (hV : Nat.card V = n) (hE : G.edgeSet.ncard = E)
    (hiso : ∀ v, ∃ w, G.Adj v w)
    (hk : ∀ σ : Equiv.Perm G.Dart, IsRotation G σ → ∀ d : G.Dart, ∀ j : ℕ, 0 < j → j < k →
      ((facePerm G σ) ^ j) d ≠ d)
    (hnum : 2 * E + k * n < k * (2 + E)) : 0 ∉ gset G := by
  rintro ⟨σ, hσ, heq⟩
  have hI : {v : V | ∀ w : V, ¬ G.Adj v w} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨w, hw⟩ := hiso v
    exact hv w hw
  have hfin : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hQ := mul_card_quot_le (facePerm G σ) k (hk σ hσ)
  rw [card_dart, hE] at hQ
  have hc : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  have hF : numFaces G σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) := by
    unfold numFaces
    rw [hI, Set.ncard_empty, add_zero]
  rw [hF, hV, hE] at heq
  have h1 : 2 + E ≤ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) + n := by
    omega
  have h2 := Nat.mul_le_mul_left k h1
  rw [Nat.mul_add, Nat.mul_add] at h2
  rw [Nat.mul_add] at hnum
  omega

/-! ## Rotation systems from tables -/

/-- The rotation permutation defined by next and previous tables. -/
def rotPerm {V : Type} (G : SimpleGraph V) (nxt prv : V → V → V)
    (h_nxt : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h_prv : ∀ v w, G.Adj v w → G.Adj v (prv v w))
    (h_pn : ∀ v w, G.Adj v w → prv v (nxt v w) = w)
    (h_np : ∀ v w, G.Adj v w → nxt v (prv v w) = w) : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, nxt d.fst d.snd), h_nxt _ _ d.adj⟩
  invFun d := ⟨(d.fst, prv d.fst d.snd), h_prv _ _ d.adj⟩
  left_inv d := by
    apply Dart.ext
    show (d.fst, prv d.fst (nxt d.fst d.snd)) = (d.fst, d.snd)
    rw [h_pn _ _ d.adj]
  right_inv d := by
    apply Dart.ext
    show (d.fst, nxt d.fst (prv d.fst d.snd)) = (d.fst, d.snd)
    rw [h_np _ _ d.adj]

/-- A graph in which every vertex is within distance two of `r` has one component. -/
theorem card_cc_eq_one {V : Type} (G : SimpleGraph V) (r : V)
    (h_conn : ∀ v, v = r ∨ G.Adj v r ∨ ∃ z, G.Adj v z ∧ G.Adj z r) :
    Nat.card G.ConnectedComponent = 1 := by
  have hr : ∀ v, G.Reachable v r := by
    intro v
    rcases h_conn v with rfl | h | ⟨z, h1, h2⟩
    · exact Reachable.refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  have hpre : G.Preconnected := fun u v => (hr u).trans (hr v).symm
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hpre.subsingleton_connectedComponent, ⟨G.connectedComponentMk r⟩⟩

/-- Membership in the genus set from a local certificate. -/
theorem mem_gset_of_cert {V : Type} [Fintype V] (G : SimpleGraph V)
    (nxt prv : V → V → V) (rpos fpos : V → V → ℕ) (F : ℕ) (lab : V → V → Fin F) (E g : ℕ) (r : V)
    (h_nxt : ∀ v w, G.Adj v w → G.Adj v (nxt v w))
    (h_prv : ∀ v w, G.Adj v w → G.Adj v (prv v w))
    (h_pn : ∀ v w, G.Adj v w → prv v (nxt v w) = w)
    (h_np : ∀ v w, G.Adj v w → nxt v (prv v w) = w)
    (h_rpos : ∀ v w, G.Adj v w → rpos v w ≠ 0 → rpos v (prv v w) < rpos v w)
    (h_rroot : ∀ v w w', G.Adj v w → G.Adj v w' → rpos v w = 0 → rpos v w' = 0 → w = w')
    (h_lab : ∀ v w, G.Adj v w → lab w (nxt w v) = lab v w)
    (h_fpos : ∀ v w, G.Adj v w → fpos v w ≠ 0 → fpos (prv v w) v < fpos v w)
    (h_froot : ∀ v w v' w', G.Adj v w → G.Adj v' w' → fpos v w = 0 → fpos v' w' = 0 →
      lab v w = lab v' w' → v = v' ∧ w = w')
    (h_surj : ∀ i : Fin F, ∃ v w, G.Adj v w ∧ lab v w = i)
    (h_iso : ∀ v, ∃ w, G.Adj v w)
    (h_conn : ∀ v, v = r ∨ G.Adj v r ∨ ∃ z, G.Adj v z ∧ G.Adj z r)
    (h_E : G.edgeSet.ncard = E)
    (h_euler : (Fintype.card V : ℤ) + F = E + 2 - 2 * g) : g ∈ gset G := by
  refine ⟨rotPerm G nxt prv h_nxt h_prv h_pn h_np, ?_, ?_⟩
  · intro d d'
    refine sameCycle_iff_of_cert _ (fun t : G.Dart => t.fst) (fun t : G.Dart => rpos t.fst t.snd)
      (fun x => rfl) ?_ ?_ d d'
    · intro x hx
      refine ⟨⟨(x.fst, prv x.fst x.snd), h_prv _ _ x.adj⟩, ?_, h_rpos _ _ x.adj hx⟩
      apply Dart.ext
      show (x.fst, nxt x.fst (prv x.fst x.snd)) = (x.fst, x.snd)
      rw [h_np _ _ x.adj]
    · rintro ⟨⟨xv, xw⟩, hx⟩ ⟨⟨yv, yw⟩, hy⟩ h0 h0' hxy
      have hv : xv = yv := hxy
      subst hv
      have hw : xw = yw := h_rroot xv xw yw hx hy h0 h0'
      subst hw
      rfl
  · have hiff : ∀ x y : G.Dart,
        (facePerm G (rotPerm G nxt prv h_nxt h_prv h_pn h_np)).SameCycle x y ↔
          lab x.fst x.snd = lab y.fst y.snd := by
      refine sameCycle_iff_of_cert _ (fun t : G.Dart => lab t.fst t.snd)
        (fun t : G.Dart => fpos t.fst t.snd) ?_ ?_ ?_
      · intro x
        exact h_lab _ _ x.adj
      · intro x hx
        refine ⟨⟨(prv x.fst x.snd, x.fst), (h_prv _ _ x.adj).symm⟩, ?_, h_fpos _ _ x.adj hx⟩
        apply Dart.ext
        show (x.fst, nxt x.fst (prv x.fst x.snd)) = (x.fst, x.snd)
        rw [h_np _ _ x.adj]
      · rintro ⟨⟨xv, xw⟩, hx⟩ ⟨⟨yv, yw⟩, hy⟩ h0 h0' hxy
        obtain ⟨hv, hw⟩ := h_froot xv xw yv yw hx hy h0 h0' hxy
        subst hv
        subst hw
        rfl
    have hQ : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (facePerm G (rotPerm G nxt prv h_nxt h_prv h_pn h_np)))) = F := by
      apply card_quot_of_cert _ F (fun t : G.Dart => lab t.fst t.snd) hiff
      intro i
      obtain ⟨v, w, hvw, hl⟩ := h_surj i
      exact ⟨⟨(v, w), hvw⟩, hl⟩
    have hI : {v : V | ∀ w : V, ¬ G.Adj v w} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := h_iso v
      exact hv w hw
    have hF : numFaces G (rotPerm G nxt prv h_nxt h_prv h_pn h_np) = F := by
      unfold numFaces
      rw [hQ, hI, Set.ncard_empty, add_zero]
    rw [hF, h_E, card_cc_eq_one G r h_conn, Nat.card_eq_fintype_card]
    push_cast
    linarith

/-! ## Invariance under isomorphism -/

/-- The equivalence of darts induced by a graph isomorphism. -/
def dartEquiv {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.Dart ≃ G'.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.2 d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.2 d.adj⟩
  left_inv d := by
    apply Dart.ext
    show (e.symm (e d.fst), e.symm (e d.snd)) = (d.fst, d.snd)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv d := by
    apply Dart.ext
    show (e (e.symm d.fst), e (e.symm d.snd)) = (d.fst, d.snd)
    rw [e.apply_symm_apply, e.apply_symm_apply]

theorem sameCycle_permCongr {α β : Type*} (E : α ≃ β) (f : Equiv.Perm α) (x y : α) :
    (E.permCongr f).SameCycle (E x) (E y) ↔ f.SameCycle x y := by
  have key : ∀ i : ℤ, ((E.permCongr f) ^ i) (E x) = E ((f ^ i) x) := by
    intro i
    have h : (E.permCongr f) ^ i = E.permCongr (f ^ i) := by
      have h0 := map_zpow E.permCongrHom f i
      rw [Equiv.permCongrHom_coe] at h0
      exact h0.symm
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, E.injective (by rw [← key]; exact hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [key, hi]⟩

/-- The genus set is monotone along isomorphisms (hence invariant). -/
theorem gset_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {g : ℕ} (hg : g ∈ gset G) : g ∈ gset G' := by
  obtain ⟨σ, hσ, heq⟩ := hg
  refine ⟨(dartEquiv e).permCongr σ, ?_, ?_⟩
  · intro d d'
    obtain ⟨a, rfl⟩ := (dartEquiv e).surjective d
    obtain ⟨b, rfl⟩ := (dartEquiv e).surjective d'
    rw [sameCycle_permCongr, hσ a b]
    show a.fst = b.fst ↔ e a.fst = e b.fst
    exact e.injective.eq_iff.symm
  · have hface : facePerm G' ((dartEquiv e).permCongr σ) =
        (dartEquiv e).permCongr (facePerm G σ) := by
      ext d : 1
      rfl
    have hQ : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        (facePerm G' ((dartEquiv e).permCongr σ)))) =
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) := by
      rw [hface]
      refine (Nat.card_congr (Quotient.congr (dartEquiv e) ?_)).symm
      intro a b
      exact (sameCycle_permCongr (dartEquiv e) (facePerm G σ) a b).symm
    have hI : {v' : W | ∀ w' : W, ¬ G'.Adj v' w'} = e '' {v : V | ∀ w : V, ¬ G.Adj v w} := by
      ext v'
      constructor
      · intro hv'
        refine ⟨e.symm v', ?_, e.apply_symm_apply v'⟩
        intro w hw
        apply hv' (e w)
        have := e.map_rel_iff.2 hw
        rwa [e.apply_symm_apply] at this
      · rintro ⟨v, hv, rfl⟩ w' hw'
        apply hv (e.symm w')
        apply e.map_rel_iff.1
        rwa [e.apply_symm_apply]
    have hF : numFaces G' ((dartEquiv e).permCongr σ) = numFaces G σ := by
      unfold numFaces
      rw [hQ, hI, Set.ncard_image_of_injective _ e.injective]
    have hE : G'.edgeSet.ncard = G.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr e.mapEdgeSet).symm
    have hC : Nat.card G'.ConnectedComponent = Nat.card G.ConnectedComponent :=
      (Nat.card_congr e.connectedComponentEquiv).symm
    have hV : Nat.card W = Nat.card V := (Nat.card_congr e.toEquiv).symm
    rw [hF, hE, hC, hV]
    exact heq

/-! ## Short faces are impossible -/

theorem face_ne {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart} (h : IsRotation G σ)
    (d : G.Dart) : facePerm G σ d ≠ d := by
  intro heq
  have h1 := face_fst h d
  rw [heq] at h1
  exact d.fst_ne_snd h1

theorem face_pow_ne_three {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart}
    (h : IsRotation G σ) (hdeg : ∀ v, ∃ w w', w ≠ w' ∧ G.Adj v w ∧ G.Adj v w') (d : G.Dart)
    (j : ℕ) (hj0 : 0 < j) (hj : j < 3) : ((facePerm G σ) ^ j) d ≠ d := by
  interval_cases j
  · rw [pow_one]
    exact face_ne h d
  · rw [pow_two, Equiv.Perm.mul_apply]
    exact face_sq_ne h hdeg d

theorem face_pow_ne_four {V : Type} {G : SimpleGraph V} {σ : Equiv.Perm G.Dart}
    (h : IsRotation G σ) (hdeg : ∀ v, ∃ w w', w ≠ w' ∧ G.Adj v w ∧ G.Adj v w')
    (c : V → Bool) (hc : ∀ v w, G.Adj v w → c v ≠ c w) (d : G.Dart)
    (j : ℕ) (hj0 : 0 < j) (hj : j < 4) : ((facePerm G σ) ^ j) d ≠ d := by
  interval_cases j
  · rw [pow_one]
    exact face_ne h d
  · rw [pow_two, Equiv.Perm.mul_apply]
    exact face_sq_ne h hdeg d
  · have e3 : (facePerm G σ) ^ 3 = facePerm G σ * (facePerm G σ * facePerm G σ) := by
      rw [pow_succ', pow_two]
    rw [e3, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact face_cube_ne h c hc d

/-- Counting edges through ordered adjacent pairs. -/
theorem ncard_edgeSet_of_filter {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (E : ℕ)
    (h : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = 2 * E) :
    G.edgeSet.ncard = E := by
  have h1 : Nat.card G.Dart = (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun d => ⟨d.toProd, d.adj⟩
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun d => rfl
        right_inv := fun p => rfl }
  have h2 := card_dart G
  omega

/-! ## The graphs -/

/-- Adjacency of the complete graph on `{0,..,4}` inside `Fin 9`. -/
def adj5 (v w : Fin 9) : Prop := v.val ≠ w.val ∧ v.val < 5 ∧ w.val < 5

/-- Adjacency of the complete bipartite graph on `{3,..,8}` inside `Fin 9`, with sides
`{3,4,5}` and `{6,7,8}`. -/
def adj33 (v w : Fin 9) : Prop :=
  (3 ≤ v.val ∧ v.val < 6 ∧ 6 ≤ w.val) ∨ (3 ≤ w.val ∧ w.val < 6 ∧ 6 ≤ v.val)

instance : DecidableRel adj5 := fun v w =>
  inferInstanceAs (Decidable (v.val ≠ w.val ∧ v.val < 5 ∧ w.val < 5))

instance : DecidableRel adj33 := fun v w =>
  inferInstanceAs (Decidable
    ((3 ≤ v.val ∧ v.val < 6 ∧ 6 ≤ w.val) ∨ (3 ≤ w.val ∧ w.val < 6 ∧ 6 ≤ v.val)))

/-- `K₅` and `K₃,₃` glued along the vertices `3` and `4`. -/
def G9 : SimpleGraph (Fin 9) where
  Adj v w := adj5 v w ∨ adj33 v w
  symm := ⟨fun _ _ h => by unfold adj5 adj33 at *; omega⟩
  loopless := ⟨fun _ h => by unfold adj5 adj33 at *; omega⟩

instance : DecidableRel G9.Adj := fun v w =>
  inferInstanceAs (Decidable (adj5 v w ∨ adj33 v w))

/-- `K₅` on `Fin 5`. -/
def K5 : SimpleGraph (Fin 5) where
  Adj v w := v.val ≠ w.val
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K5.Adj := fun v w => inferInstanceAs (Decidable (v.val ≠ w.val))

/-- `K₃,₃` on `Fin 6` with sides `{0,1,2}` and `{3,4,5}`. -/
def K33 : SimpleGraph (Fin 6) where
  Adj v w := (v.val < 3 ∧ 3 ≤ w.val) ∨ (w.val < 3 ∧ 3 ≤ v.val)
  symm := ⟨fun v w h => Or.symm h⟩
  loopless := ⟨fun v h => by omega⟩

instance : DecidableRel K33.Adj := fun v w =>
  inferInstanceAs (Decidable ((v.val < 3 ∧ 3 ≤ w.val) ∨ (w.val < 3 ∧ 3 ≤ v.val)))

/-! ## Certificates (generated and checked by a script, verified here by the kernel) -/

def nxt9 : Fin 9 → Fin 9 → Fin 9 :=
  ![![0, 2, 3, 4, 1, 0, 0, 0, 0],
    ![3, 0, 0, 4, 2, 0, 0, 0, 0],
    ![1, 4, 0, 0, 3, 0, 0, 0, 0],
    ![2, 7, 4, 0, 8, 0, 1, 0, 6],
    ![7, 6, 1, 2, 0, 0, 0, 8, 3],
    ![0, 0, 0, 0, 0, 0, 8, 6, 7],
    ![0, 0, 0, 5, 3, 4, 0, 0, 0],
    ![0, 0, 0, 5, 3, 4, 0, 0, 0],
    ![0, 0, 0, 4, 5, 3, 0, 0, 0]]

def prv9 : Fin 9 → Fin 9 → Fin 9 :=
  ![![0, 4, 1, 2, 3, 0, 0, 0, 0],
    ![2, 0, 4, 0, 3, 0, 0, 0, 0],
    ![3, 0, 0, 4, 1, 0, 0, 0, 0],
    ![7, 6, 0, 0, 2, 0, 8, 1, 4],
    ![6, 2, 3, 8, 0, 0, 1, 0, 7],
    ![0, 0, 0, 0, 0, 0, 7, 8, 6],
    ![0, 0, 0, 4, 5, 3, 0, 0, 0],
    ![0, 0, 0, 4, 5, 3, 0, 0, 0],
    ![0, 0, 0, 5, 3, 4, 0, 0, 0]]

def rpos9 : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 2, 3, 0, 0, 0, 0, 0],
    ![1, 0, 0, 2, 3, 0, 0, 0, 0],
    ![2, 3, 0, 1, 0, 0, 0, 0, 0],
    ![6, 4, 0, 0, 1, 0, 3, 5, 2],
    ![1, 6, 5, 4, 0, 0, 0, 2, 3],
    ![0, 0, 0, 0, 0, 0, 1, 0, 2],
    ![0, 0, 0, 0, 2, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 2, 0, 0, 0],
    ![0, 0, 0, 2, 0, 1, 0, 0, 0]]

def fpos9 : Fin 9 → Fin 9 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 0, 1, 0, 0, 0, 0, 0],
    ![2, 1, 0, 0, 1, 0, 0, 0, 0],
    ![3, 3, 1, 0, 1, 0, 0, 2, 0],
    ![6, 2, 2, 2, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 4, 2, 2],
    ![0, 0, 0, 2, 5, 1, 0, 0, 0],
    ![0, 0, 0, 2, 3, 3, 0, 0, 0],
    ![0, 0, 0, 3, 1, 1, 0, 0, 0]]

def lab9 : Fin 9 → Fin 9 → Fin 10 :=
  ![![0, 0, 1, 2, 3, 0, 0, 0, 0],
    ![1, 0, 4, 0, 5, 0, 0, 0, 0],
    ![2, 1, 0, 6, 4, 0, 0, 0, 0],
    ![3, 5, 2, 0, 6, 0, 7, 0, 8],
    ![0, 4, 6, 8, 0, 0, 5, 3, 9],
    ![0, 0, 0, 0, 0, 0, 0, 9, 7],
    ![0, 0, 0, 5, 0, 7, 0, 0, 0],
    ![0, 0, 0, 3, 9, 0, 0, 0, 0],
    ![0, 0, 0, 7, 8, 9, 0, 0, 0]]

def nxt5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 2, 3, 4, 1],
    ![3, 0, 0, 4, 2],
    ![1, 4, 0, 0, 3],
    ![2, 0, 4, 0, 1],
    ![3, 0, 1, 2, 0]]

def prv5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 4, 1, 2, 3],
    ![2, 0, 4, 0, 3],
    ![3, 0, 0, 4, 1],
    ![1, 4, 0, 0, 2],
    ![1, 2, 3, 0, 0]]

def rpos5 : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1, 2, 3, 0],
    ![1, 0, 0, 2, 3],
    ![2, 3, 0, 1, 0],
    ![3, 2, 0, 0, 1],
    ![0, 3, 2, 1, 0]]

def fpos5 : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 0, 0, 3],
    ![2, 0, 0, 1, 6],
    ![2, 1, 0, 0, 1],
    ![2, 5, 1, 0, 1],
    ![7, 2, 2, 4, 0]]

def lab5 : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 0, 1, 2, 0],
    ![1, 0, 3, 0, 0],
    ![2, 1, 0, 4, 3],
    ![0, 0, 2, 0, 4],
    ![0, 3, 4, 0, 0]]

def nxt6 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 0, 0, 4, 5, 3],
    ![0, 0, 0, 4, 5, 3],
    ![0, 0, 0, 5, 3, 4],
    ![2, 0, 1, 0, 0, 0],
    ![2, 0, 1, 0, 0, 0],
    ![1, 2, 0, 0, 0, 0]]

def prv6 : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 0, 0, 5, 3, 4],
    ![0, 0, 0, 5, 3, 4],
    ![0, 0, 0, 4, 5, 3],
    ![1, 2, 0, 0, 0, 0],
    ![1, 2, 0, 0, 0, 0],
    ![2, 0, 1, 0, 0, 0]]

def rpos6 : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 0, 1, 2, 0],
    ![0, 0, 0, 0, 1, 2],
    ![0, 0, 0, 1, 0, 2],
    ![0, 2, 1, 0, 0, 0],
    ![1, 0, 2, 0, 0, 0],
    ![2, 0, 1, 0, 0, 0]]

def fpos6 : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 6],
    ![0, 0, 0, 8, 4, 0],
    ![0, 0, 0, 2, 2, 2],
    ![9, 3, 1, 0, 0, 0],
    ![5, 3, 1, 0, 0, 0],
    ![3, 7, 1, 0, 0, 0]]

def lab6 : Fin 6 → Fin 6 → Fin 3 :=
  ![![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 2],
    ![0, 0, 0, 1, 2, 0],
    ![1, 1, 0, 0, 0, 0],
    ![1, 2, 1, 0, 0, 0],
    ![0, 1, 2, 0, 0, 0]]


/-! ## The glued graph embeds in the torus -/

theorem G9_edges : G9.edgeSet.ncard = 19 :=
  ncard_edgeSet_of_filter G9 19 (by decide +kernel)

theorem G9_mem : 1 ∈ gset G9 :=
  mem_gset_of_cert G9 nxt9 prv9 rpos9 fpos9 10 lab9 19 1 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    G9_edges (by rw [Fintype.card_fin]; norm_num)

/-! ## `K₅` has genus at least one -/

theorem K5_edges : K5.edgeSet.ncard = 10 :=
  ncard_edgeSet_of_filter K5 10 (by decide +kernel)

theorem K5_mem : 1 ∈ gset K5 :=
  mem_gset_of_cert K5 nxt5 prv5 rpos5 fpos5 5 lab5 10 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K5_edges (by rw [Fintype.card_fin]; norm_num)

theorem K5_deg : ∀ v, ∃ w w', w ≠ w' ∧ K5.Adj v w ∧ K5.Adj v w' := by decide +kernel

theorem K5_zero : 0 ∉ gset K5 :=
  zero_notMem_gset K5 3 5 10 (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) K5_edges
    (by decide +kernel)
    (fun σ hσ d j hj0 hj => face_pow_ne_three hσ K5_deg d j hj0 hj) (by norm_num)

/-! ## `K₃,₃` has genus at least one -/

theorem K33_edges : K33.edgeSet.ncard = 9 :=
  ncard_edgeSet_of_filter K33 9 (by decide +kernel)

theorem K33_mem : 1 ∈ gset K33 :=
  mem_gset_of_cert K33 nxt6 prv6 rpos6 fpos6 3 lab6 9 1 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    K33_edges (by rw [Fintype.card_fin]; norm_num)

theorem K33_deg : ∀ v, ∃ w w', w ≠ w' ∧ K33.Adj v w ∧ K33.Adj v w' := by decide +kernel

theorem K33_col : ∀ v w, K33.Adj v w → (decide (v.val < 3)) ≠ (decide (w.val < 3)) := by
  decide +kernel

theorem K33_zero : 0 ∉ gset K33 :=
  zero_notMem_gset K33 4 6 9 (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) K33_edges
    (by decide +kernel)
    (fun σ hσ d j hj0 hj =>
      face_pow_ne_four hσ K33_deg (fun v => decide (v.val < 3)) K33_col d j hj0 hj)
    (by norm_num)

/-! ## The two subgraphs -/

/-- The copy of `K₅` inside `G9`. -/
def H5 : G9.Subgraph where
  verts := {v | v.val < 5}
  Adj := adj5
  adj_sub := fun h => Or.inl h
  edge_vert := fun h => h.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

/-- The copy of `K₃,₃` inside `G9`. -/
def H33 : G9.Subgraph where
  verts := {v | 3 ≤ v.val}
  Adj := adj33
  adj_sub := fun h => Or.inr h
  edge_vert := fun {v w} h => by
    have h' : (3 ≤ v.val ∧ v.val < 6 ∧ 6 ≤ w.val) ∨ (3 ≤ w.val ∧ w.val < 6 ∧ 6 ≤ v.val) := h
    show 3 ≤ v.val
    omega
  symm := ⟨fun _ _ h => Or.symm h⟩

/-- The copy of `K₅` is isomorphic to `K5`. -/
def iso5 : H5.coe ≃g K5 where
  toFun v := ⟨v.1.1, v.2⟩
  invFun i := ⟨⟨i.1, by have := i.2; omega⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro v w
    show (v.1.1 ≠ w.1.1) ↔ (v.1.1 ≠ w.1.1 ∧ v.1.1 < 5 ∧ w.1.1 < 5)
    exact ⟨fun h => ⟨h, v.2, w.2⟩, fun h => h.1⟩

/-- The copy of `K₃,₃` is isomorphic to `K33`. -/
def iso33 : H33.coe ≃g K33 where
  toFun v := ⟨v.1.1 - 3, by
    have h1 : 3 ≤ v.1.1 := v.2
    have h2 := v.1.2
    omega⟩
  invFun i := ⟨⟨i.1 + 3, by have := i.2; omega⟩, by
    show 3 ≤ i.1 + 3
    omega⟩
  left_inv v := by
    have h1 : 3 ≤ v.1.1 := v.2
    apply Subtype.ext
    apply Fin.ext
    show v.1.1 - 3 + 3 = v.1.1
    omega
  right_inv i := by
    apply Fin.ext
    show i.1 + 3 - 3 = i.1
    omega
  map_rel_iff' := by
    intro v w
    have h1 : 3 ≤ v.1.1 := v.2
    have h2 : 3 ≤ w.1.1 := w.2
    show ((v.1.1 - 3 < 3 ∧ 3 ≤ w.1.1 - 3) ∨ (w.1.1 - 3 < 3 ∧ 3 ≤ v.1.1 - 3)) ↔
      ((3 ≤ v.1.1 ∧ v.1.1 < 6 ∧ 6 ≤ w.1.1) ∨ (3 ≤ w.1.1 ∧ w.1.1 < 6 ∧ 6 ≤ v.1.1))
    omega

theorem H5_genus : 1 ≤ genus H5.coe :=
  one_le_genus H5.coe ⟨1, gset_iso iso5.symm K5_mem⟩ (fun h0 => K5_zero (gset_iso iso5 h0))

theorem H33_genus : 1 ≤ genus H33.coe :=
  one_le_genus H33.coe ⟨1, gset_iso iso33.symm K33_mem⟩ (fun h0 => K33_zero (gset_iso iso33 h0))

theorem H_disjoint : Disjoint H5.edgeSet H33.edgeSet := by
  rw [Set.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | _ v w =>
    rw [Subgraph.mem_edgeSet, Subgraph.mem_edgeSet]
    intro h1 h2
    have h1' : v.val ≠ w.val ∧ v.val < 5 ∧ w.val < 5 := h1
    have h2' : (3 ≤ v.val ∧ v.val < 6 ∧ 6 ≤ w.val) ∨ (3 ≤ w.val ∧ w.val < 6 ∧ 6 ≤ v.val) := h2
    omega

theorem H_verts : (H5.verts ∩ H33.verts).ncard ≤ 2 := by
  have hsub : H5.verts ∩ H33.verts ⊆ ({3, 4} : Set (Fin 9)) := by
    rintro v ⟨h1, h2⟩
    have h1' : v.val < 5 := h1
    have h2' : 3 ≤ v.val := h2
    have h3 : v.val = 3 ∨ v.val = 4 := by omega
    rcases h3 with h3 | h3
    · exact Or.inl (Fin.ext h3)
    · exact Or.inr (Fin.ext h3)
  calc (H5.verts ∩ H33.verts).ncard ≤ ({3, 4} : Set (Fin 9)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = 2 := Set.ncard_pair (by decide)

theorem H_pair : ∀ i j : Fin 2, i ≠ j →
    Disjoint (![H5, H33] i).edgeSet (![H5, H33] j).edgeSet ∧
      ((![H5, H33] i).verts ∩ (![H5, H33] j).verts).ncard ≤ 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨H_disjoint, H_verts⟩
  · exact ⟨H_disjoint.symm, by rw [Set.inter_comm]; exact H_verts⟩
  · exact absurd rfl hij

/-- The statement, applied to the two subgraphs, would give `1 + 1 ≤ 1`. -/
theorem contradiction_of_main
    (h : (∑ i : Fin 2, genus (![H5, H33] i).coe) ≤ genus G9) : False := by
  rw [Fin.sum_univ_two] at h
  have h' : genus H5.coe + genus H33.coe ≤ genus G9 := h
  have h1 := H5_genus
  have h2 := H33_genus
  have h3 := genus_le_of_mem G9 G9_mem
  omega

end OMA.D159627

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  exact OMA.D159627.contradiction_of_main
    (h (Fin 9) OMA.D159627.G9 2 ![OMA.D159627.H5, OMA.D159627.H33] OMA.D159627.H_pair)
