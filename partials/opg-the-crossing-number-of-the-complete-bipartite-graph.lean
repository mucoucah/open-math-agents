import OMAStatements.S_opg_the_crossing_number_of_the_complete_bipartite_graph

-- Problem: The Crossing Number of the Complete Bipartite Graph
-- Upstream: formal-conjectures statements/opg-the-crossing-number-of-the-complete-bipartite-graph.lean:0 (declaration OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- PARTIAL (relay leg 2). Proved here: the degenerate cases m <= 1 or n <= 1, where any two
-- edges are adjacent, so every drawing has zero crossings and both sides are 0; and m = 2 or n = 2
-- (explicit crossing-free straight-line drawings of K_{2,n} and K_{m,2}).
-- Open: the remaining range (Zarankiewicz conjecture: explicit drawing for the upper bound,
-- and the lower bound for every good drawing).

namespace OMA.ZarPartial

open OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph

open Classical in
/-- If any two edges are adjacent, a drawing has no crossings. -/
lemma crossings_eq_zero_of_adj {m n : ℕ}
    (h : ∀ e e' : Fin m × Fin n, Adjacent e e') (D : Drawing m n) : D.crossings = 0 := by
  unfold Drawing.crossings
  have key : ∀ s : Finset ((Fin m × Fin n) × (Fin m × Fin n)), s.card = 0 → s.card / 2 = 0 := by
    intro s hs
    rw [hs]
  apply key
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact hp.1 (h p.1 p.2)

/-- If any two edges are adjacent, the crossing number is zero. -/
lemma crK_eq_zero_of_adj {m n : ℕ}
    (h : ∀ e e' : Fin m × Fin n, Adjacent e e') : crK m n = 0 := by
  unfold crK
  rw [Nat.sInf_eq_zero]
  by_cases hne : (Set.range (Drawing.crossings (m := m) (n := n))).Nonempty
  · left
    obtain ⟨x, D, rfl⟩ := hne
    exact ⟨D, crossings_eq_zero_of_adj h D⟩
  · right
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- The case m <= 1 of the target. -/
lemma crK_left_le_one {m n : ℕ} (hm : m ≤ 1) :
    crK m n = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  have hsub : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.mpr hm
  have h2 : m / 2 = 0 := by omega
  rw [crK_eq_zero_of_adj (fun e e' => Or.inl (Subsingleton.elim _ _)), h2]
  simp

/-- The case n <= 1 of the target. -/
lemma crK_right_le_one {m n : ℕ} (hn : n ≤ 1) :
    crK m n = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have h2 : n / 2 = 0 := by omega
  rw [crK_eq_zero_of_adj (fun e e' => Or.inr (Subsingleton.elim _ _)), h2]
  simp

/-- sign attached to the two left vertices -/
noncomputable def sgn (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma sgn_ne_zero (i : Fin 2) : sgn i ≠ 0 := by
  unfold sgn
  split_ifs <;> norm_num

lemma sgn_cases (i i' : Fin 2) :
    (i = i' ∧ sgn i = sgn i') ∨ (i ≠ i' ∧ sgn i' = - sgn i) := by
  fin_cases i <;> fin_cases i' <;> simp [sgn]

/-- vertices: left ones at (0, 1), (0, -1), right ones at (j + 1, 0) -/
noncomputable def pos2 (n : ℕ) : Fin 2 ⊕ Fin n → Plane
  | Sum.inl i => !₂[0, sgn i]
  | Sum.inr j => !₂[((j : ℕ) : ℝ) + 1, 0]

/-- straight segments -/
noncomputable def arc2 (n : ℕ) (e : Fin 2 × Fin n) (t : unitInterval) : Plane :=
  AffineMap.lineMap (pos2 n (Sum.inl e.1)) (pos2 n (Sum.inr e.2)) (t : ℝ)

lemma pos2_inl_fst (n : ℕ) (i : Fin 2) : pos2 n (Sum.inl i) 0 = 0 := by simp [pos2]
lemma pos2_inl_snd (n : ℕ) (i : Fin 2) : pos2 n (Sum.inl i) 1 = sgn i := by simp [pos2]
lemma pos2_inr_fst (n : ℕ) (j : Fin n) : pos2 n (Sum.inr j) 0 = ((j : ℕ) : ℝ) + 1 := by
  simp [pos2]
lemma pos2_inr_snd (n : ℕ) (j : Fin n) : pos2 n (Sum.inr j) 1 = 0 := by simp [pos2]

lemma arc2_fst (n : ℕ) (e : Fin 2 × Fin n) (t : unitInterval) :
    arc2 n e t 0 = (t : ℝ) * (((e.2 : ℕ) : ℝ) + 1) := by
  simp [arc2, pos2, AffineMap.lineMap_apply_module]

lemma arc2_snd (n : ℕ) (e : Fin 2 × Fin n) (t : unitInterval) :
    arc2 n e t 1 = (1 - (t : ℝ)) * sgn e.1 := by
  simp [arc2, pos2, AffineMap.lineMap_apply_module]

lemma arc2_zero (n : ℕ) (e : Fin 2 × Fin n) : arc2 n e 0 = pos2 n (Sum.inl e.1) := by
  simp [arc2]

lemma arc2_one (n : ℕ) (e : Fin 2 × Fin n) : arc2 n e 1 = pos2 n (Sum.inr e.2) := by
  simp [arc2]

lemma ui01 : (0 : unitInterval) ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  simp at this

/-- two segments meet only in the trivial ways -/
lemma arc2_meet (n : ℕ) (e e' : Fin 2 × Fin n) (t t' : unitInterval)
    (h : arc2 n e t = arc2 n e' t') :
    e = e' ∨ (t = 0 ∧ t' = 0 ∧ e.1 = e'.1) ∨ (t = 1 ∧ t' = 1 ∧ e.2 = e'.2) := by
  have h0 : arc2 n e t 0 = arc2 n e' t' 0 := by rw [h]
  have h1 : arc2 n e t 1 = arc2 n e' t' 1 := by rw [h]
  rw [arc2_fst, arc2_fst] at h0
  rw [arc2_snd, arc2_snd] at h1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ht1' : (t' : ℝ) ≤ 1 := t'.2.2
  have hs := sgn_ne_zero e.1
  rcases sgn_cases e.1 e'.1 with ⟨hi, hsg⟩ | ⟨hi, hsg⟩
  · rw [← hsg] at h1
    have htt : (t : ℝ) = t' := by
      have h5 := mul_right_cancel₀ hs h1
      linarith
    have htt' : t = t' := Subtype.ext htt
    subst htt'
    by_cases hj : e.2 = e'.2
    · left
      exact Prod.ext hi hj
    · right
      left
      have hjr : ((e.2 : ℕ) : ℝ) ≠ ((e'.2 : ℕ) : ℝ) := by
        intro hc
        exact hj (Fin.ext (Nat.cast_injective hc))
      have h2 : (t : ℝ) * ((((e.2 : ℕ) : ℝ) + 1) - (((e'.2 : ℕ) : ℝ) + 1)) = 0 := by
        rw [mul_sub]
        exact sub_eq_zero.mpr h0
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact ⟨Subtype.ext h3, Subtype.ext h3, hi⟩
      · exfalso
        apply hjr
        linarith
  · rw [hsg] at h1
    have h4 : (1 - (t : ℝ)) = -(1 - (t' : ℝ)) := by
      apply mul_right_cancel₀ hs
      rw [h1]
      ring
    have e1 : (t : ℝ) = 1 := by linarith
    have e2 : (t' : ℝ) = 1 := by linarith
    right
    right
    refine ⟨Subtype.ext e1, Subtype.ext e2, ?_⟩
    rw [e1, e2] at h0
    have h6 : ((e.2 : ℕ) : ℝ) = ((e'.2 : ℕ) : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h6)

/-- a crossing-free straight-line drawing of K_{2,n} -/
noncomputable def draw2 (n : ℕ) : Drawing 2 n where
  pos := pos2 n
  pos_inj := by
    intro v w h
    have h0 : pos2 n v 0 = pos2 n w 0 := by rw [h]
    have h1 : pos2 n v 1 = pos2 n w 1 := by rw [h]
    rcases v with i | j <;> rcases w with i' | j'
    · rw [pos2_inl_snd, pos2_inl_snd] at h1
      rcases sgn_cases i i' with ⟨hi, _⟩ | ⟨_, hsg⟩
      · rw [hi]
      · exfalso
        exact sgn_ne_zero i (by linarith)
    · rw [pos2_inl_fst, pos2_inr_fst] at h0
      exfalso
      have h7 : (0 : ℝ) ≤ ((j' : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [pos2_inr_fst, pos2_inl_fst] at h0
      exfalso
      have h7 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [pos2_inr_fst, pos2_inr_fst] at h0
      have h8 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := by linarith
      rw [Fin.ext (Nat.cast_injective h8)]
  arc := arc2 n
  arc_cont := by
    intro e
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  arc_inj := by
    intro e t t' h
    have h0 : arc2 n e t 0 = arc2 n e t' 0 := by rw [h]
    rw [arc2_fst, arc2_fst] at h0
    have hpos : (((e.2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    exact Subtype.ext (mul_right_cancel₀ hpos h0)
  arc_zero := fun e => arc2_zero n e
  arc_one := fun e => arc2_one n e
  no_vertex := by
    intro e v hv1 hv2 hmem
    obtain ⟨t, ht⟩ := hmem
    rcases v with i | j
    · have h := ht.trans (arc2_zero n (i, e.2)).symm
      rcases arc2_meet n e (i, e.2) t 0 h with h1 | ⟨_, _, h1⟩ | ⟨_, h1, _⟩
      · exact hv1 (congrArg Sum.inl (congrArg Prod.fst h1).symm)
      · exact hv1 (congrArg Sum.inl h1.symm)
      · exact ui01 h1
    · have h := ht.trans (arc2_one n (e.1, j)).symm
      rcases arc2_meet n e (e.1, j) t 1 h with h1 | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
      · exact hv2 (congrArg Sum.inr (congrArg Prod.snd h1).symm)
      · exact ui01 h1.symm
      · exact hv2 (congrArg Sum.inr h1.symm)
  adjacent_meet := by
    intro e e' hne h1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
      rcases arc2_meet n e e' t t' ht'.symm with h | ⟨h, _, _⟩ | ⟨_, _, h⟩
      · exact absurd h hne
      · rw [h]
        exact arc2_zero n e
      · exact absurd (Prod.ext h1 h) hne
    · intro hx
      rw [hx]
      refine ⟨⟨0, arc2_zero n e⟩, ⟨0, ?_⟩⟩
      rw [arc2_zero, h1]
  adjacent_meet' := by
    intro e e' hne h1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
      rcases arc2_meet n e e' t t' ht'.symm with h | ⟨_, _, h⟩ | ⟨h, _, _⟩
      · exact absurd h hne
      · exact absurd (Prod.ext h h1) hne
      · rw [h]
        exact arc2_one n e
    · intro hx
      rw [hx]
      refine ⟨⟨1, arc2_one n e⟩, ⟨1, ?_⟩⟩
      rw [arc2_one, h1]
  nonadjacent_meet := by
    intro e e' hadj x hx y _
    exfalso
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := hx
    rcases arc2_meet n e e' t t' (ht.trans ht'.symm) with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hadj (Or.inl (congrArg Prod.fst h))
    · exact hadj (Or.inl h)
    · exact hadj (Or.inr h)
  no_triple := by
    intro p hp e₁ e₂ e₃ h1 h2 _
    left
    obtain ⟨t, ht⟩ := h1
    obtain ⟨t', ht'⟩ := h2
    rcases arc2_meet n e₁ e₂ t t' (ht.trans ht'.symm) with h | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h
    · exfalso
      apply hp
      refine ⟨Sum.inl e₁.1, ?_⟩
      rw [← ht, h]
      exact (arc2_zero n e₁).symm
    · exfalso
      apply hp
      refine ⟨Sum.inr e₁.2, ?_⟩
      rw [← ht, h]
      exact (arc2_one n e₁).symm

open Classical in
lemma draw2_crossings (n : ℕ) : (draw2 n).crossings = 0 := by
  unfold Drawing.crossings
  have key : ∀ s : Finset ((Fin 2 × Fin n) × (Fin 2 × Fin n)), s.card = 0 → s.card / 2 = 0 := by
    intro s hs
    rw [hs]
  apply key
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  obtain ⟨hadj, x, ⟨t, ht⟩, ⟨t', ht'⟩⟩ := hp
  have hmeet : arc2 n p.1 t = arc2 n p.2 t' := ht.trans ht'.symm
  rcases arc2_meet n p.1 p.2 t t' hmeet with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact hadj (Or.inl (congrArg Prod.fst h))
  · exact hadj (Or.inl h)
  · exact hadj (Or.inr h)

/-- K_{2,n} is planar: its crossing number is zero. -/
lemma crK_two_left (n : ℕ) : crK 2 n = 0 := by
  unfold crK
  rw [Nat.sInf_eq_zero]
  left
  exact ⟨draw2 n, draw2_crossings n⟩

/-- mirrored vertices: left ones at (i + 1, 0), right ones at (0, 1), (0, -1) -/
noncomputable def pos2R (m : ℕ) : Fin m ⊕ Fin 2 → Plane
  | Sum.inl i => !₂[((i : ℕ) : ℝ) + 1, 0]
  | Sum.inr j => !₂[0, sgn j]

/-- straight segments (mirrored drawing) -/
noncomputable def arc2R (m : ℕ) (e : Fin m × Fin 2) (t : unitInterval) : Plane :=
  AffineMap.lineMap (pos2R m (Sum.inl e.1)) (pos2R m (Sum.inr e.2)) (t : ℝ)

lemma pos2R_inl_fst (m : ℕ) (i : Fin m) : pos2R m (Sum.inl i) 0 = ((i : ℕ) : ℝ) + 1 := by
  simp [pos2R]
lemma pos2R_inl_snd (m : ℕ) (i : Fin m) : pos2R m (Sum.inl i) 1 = 0 := by simp [pos2R]
lemma pos2R_inr_fst (m : ℕ) (j : Fin 2) : pos2R m (Sum.inr j) 0 = 0 := by simp [pos2R]
lemma pos2R_inr_snd (m : ℕ) (j : Fin 2) : pos2R m (Sum.inr j) 1 = sgn j := by simp [pos2R]

lemma arc2R_fst (m : ℕ) (e : Fin m × Fin 2) (t : unitInterval) :
    arc2R m e t 0 = (1 - (t : ℝ)) * (((e.1 : ℕ) : ℝ) + 1) := by
  simp [arc2R, pos2R, AffineMap.lineMap_apply_module]

lemma arc2R_snd (m : ℕ) (e : Fin m × Fin 2) (t : unitInterval) :
    arc2R m e t 1 = (t : ℝ) * sgn e.2 := by
  simp [arc2R, pos2R, AffineMap.lineMap_apply_module]

lemma arc2R_zero (m : ℕ) (e : Fin m × Fin 2) : arc2R m e 0 = pos2R m (Sum.inl e.1) := by
  simp [arc2R]

lemma arc2R_one (m : ℕ) (e : Fin m × Fin 2) : arc2R m e 1 = pos2R m (Sum.inr e.2) := by
  simp [arc2R]

/-- two segments of the mirrored drawing meet only in the trivial ways -/
lemma arc2R_meet (m : ℕ) (e e' : Fin m × Fin 2) (t t' : unitInterval)
    (h : arc2R m e t = arc2R m e' t') :
    e = e' ∨ (t = 0 ∧ t' = 0 ∧ e.1 = e'.1) ∨ (t = 1 ∧ t' = 1 ∧ e.2 = e'.2) := by
  have h0 : arc2R m e t 0 = arc2R m e' t' 0 := by rw [h]
  have h1 : arc2R m e t 1 = arc2R m e' t' 1 := by rw [h]
  rw [arc2R_fst, arc2R_fst] at h0
  rw [arc2R_snd, arc2R_snd] at h1
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht0' : (0 : ℝ) ≤ t' := t'.2.1
  have hs := sgn_ne_zero e.2
  rcases sgn_cases e.2 e'.2 with ⟨hj, hsg⟩ | ⟨hj, hsg⟩
  · rw [← hsg] at h1
    have htt : (t : ℝ) = t' := mul_right_cancel₀ hs h1
    have htt' : t = t' := Subtype.ext htt
    subst htt'
    by_cases hi : e.1 = e'.1
    · left
      exact Prod.ext hi hj
    · right
      right
      have hir : ((e.1 : ℕ) : ℝ) ≠ ((e'.1 : ℕ) : ℝ) := by
        intro hc
        exact hi (Fin.ext (Nat.cast_injective hc))
      have h2 : (1 - (t : ℝ)) * ((((e.1 : ℕ) : ℝ) + 1) - (((e'.1 : ℕ) : ℝ) + 1)) = 0 := by
        rw [mul_sub]
        exact sub_eq_zero.mpr h0
      rcases mul_eq_zero.mp h2 with h3 | h3
      · have h9 : (t : ℝ) = 1 := by linarith
        exact ⟨Subtype.ext h9, Subtype.ext h9, hj⟩
      · exfalso
        apply hir
        linarith
  · rw [hsg] at h1
    have h4 : (t : ℝ) = -(t' : ℝ) := by
      apply mul_right_cancel₀ hs
      rw [h1]
      ring
    have e1 : (t : ℝ) = 0 := by linarith
    have e2 : (t' : ℝ) = 0 := by linarith
    right
    left
    refine ⟨Subtype.ext e1, Subtype.ext e2, ?_⟩
    rw [e1, e2] at h0
    have h6 : ((e.1 : ℕ) : ℝ) = ((e'.1 : ℕ) : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h6)

/-- a crossing-free straight-line drawing of K_{m,2} -/
noncomputable def draw2R (m : ℕ) : Drawing m 2 where
  pos := pos2R m
  pos_inj := by
    intro v w h
    have h0 : pos2R m v 0 = pos2R m w 0 := by rw [h]
    have h1 : pos2R m v 1 = pos2R m w 1 := by rw [h]
    rcases v with i | j <;> rcases w with i' | j'
    · rw [pos2R_inl_fst, pos2R_inl_fst] at h0
      have h8 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
      rw [Fin.ext (Nat.cast_injective h8)]
    · rw [pos2R_inl_fst, pos2R_inr_fst] at h0
      exfalso
      have h7 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [pos2R_inr_fst, pos2R_inl_fst] at h0
      exfalso
      have h7 : (0 : ℝ) ≤ ((i' : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [pos2R_inr_snd, pos2R_inr_snd] at h1
      rcases sgn_cases j j' with ⟨hj, _⟩ | ⟨_, hsg⟩
      · rw [hj]
      · exfalso
        exact sgn_ne_zero j (by linarith)
  arc := arc2R m
  arc_cont := by
    intro e
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  arc_inj := by
    intro e t t' h
    have h0 : arc2R m e t 0 = arc2R m e t' 0 := by rw [h]
    rw [arc2R_fst, arc2R_fst] at h0
    have hpos : (((e.1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    have h5 := mul_right_cancel₀ hpos h0
    exact Subtype.ext (by linarith)
  arc_zero := fun e => arc2R_zero m e
  arc_one := fun e => arc2R_one m e
  no_vertex := by
    intro e v hv1 hv2 hmem
    obtain ⟨t, ht⟩ := hmem
    rcases v with i | j
    · have h := ht.trans (arc2R_zero m (i, e.2)).symm
      rcases arc2R_meet m e (i, e.2) t 0 h with h1 | ⟨_, _, h1⟩ | ⟨_, h1, _⟩
      · exact hv1 (congrArg Sum.inl (congrArg Prod.fst h1).symm)
      · exact hv1 (congrArg Sum.inl h1.symm)
      · exact ui01 h1
    · have h := ht.trans (arc2R_one m (e.1, j)).symm
      rcases arc2R_meet m e (e.1, j) t 1 h with h1 | ⟨_, h1, _⟩ | ⟨_, _, h1⟩
      · exact hv2 (congrArg Sum.inr (congrArg Prod.snd h1).symm)
      · exact ui01 h1.symm
      · exact hv2 (congrArg Sum.inr h1.symm)
  adjacent_meet := by
    intro e e' hne h1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
      rcases arc2R_meet m e e' t t' ht'.symm with h | ⟨h, _, _⟩ | ⟨_, _, h⟩
      · exact absurd h hne
      · rw [h]
        exact arc2R_zero m e
      · exact absurd (Prod.ext h1 h) hne
    · intro hx
      rw [hx]
      refine ⟨⟨0, arc2R_zero m e⟩, ⟨0, ?_⟩⟩
      rw [arc2R_zero, h1]
  adjacent_meet' := by
    intro e e' hne h1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
      rcases arc2R_meet m e e' t t' ht'.symm with h | ⟨_, _, h⟩ | ⟨h, _, _⟩
      · exact absurd h hne
      · exact absurd (Prod.ext h h1) hne
      · rw [h]
        exact arc2R_one m e
    · intro hx
      rw [hx]
      refine ⟨⟨1, arc2R_one m e⟩, ⟨1, ?_⟩⟩
      rw [arc2R_one, h1]
  nonadjacent_meet := by
    intro e e' hadj x hx y _
    exfalso
    obtain ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩ := hx
    rcases arc2R_meet m e e' t t' (ht.trans ht'.symm) with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact hadj (Or.inl (congrArg Prod.fst h))
    · exact hadj (Or.inl h)
    · exact hadj (Or.inr h)
  no_triple := by
    intro p hp e₁ e₂ e₃ h1 h2 _
    left
    obtain ⟨t, ht⟩ := h1
    obtain ⟨t', ht'⟩ := h2
    rcases arc2R_meet m e₁ e₂ t t' (ht.trans ht'.symm) with h | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h
    · exfalso
      apply hp
      refine ⟨Sum.inl e₁.1, ?_⟩
      rw [← ht, h]
      exact (arc2R_zero m e₁).symm
    · exfalso
      apply hp
      refine ⟨Sum.inr e₁.2, ?_⟩
      rw [← ht, h]
      exact (arc2R_one m e₁).symm

open Classical in
lemma draw2R_crossings (m : ℕ) : (draw2R m).crossings = 0 := by
  unfold Drawing.crossings
  have key : ∀ s : Finset ((Fin m × Fin 2) × (Fin m × Fin 2)), s.card = 0 → s.card / 2 = 0 := by
    intro s hs
    rw [hs]
  apply key
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  obtain ⟨hadj, x, ⟨t, ht⟩, ⟨t', ht'⟩⟩ := hp
  have hmeet : arc2R m p.1 t = arc2R m p.2 t' := ht.trans ht'.symm
  rcases arc2R_meet m p.1 p.2 t t' hmeet with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact hadj (Or.inl (congrArg Prod.fst h))
  · exact hadj (Or.inl h)
  · exact hadj (Or.inr h)

/-- K_{m,2} is planar: its crossing number is zero. -/
lemma crK_two_right (m : ℕ) : crK m 2 = 0 := by
  unfold crK
  rw [Nat.sInf_eq_zero]
  left
  exact ⟨draw2R m, draw2R_crossings m⟩

/-- Glue: an attained value that is also a lower bound is the crossing number. -/
lemma crK_eq_of_core {m n k : ℕ} (hU : ∃ D : Drawing m n, D.crossings = k)
    (hL : ∀ D : Drawing m n, k ≤ D.crossings) : crK m n = k := by
  unfold crK
  obtain ⟨D, hD⟩ := hU
  apply le_antisymm
  · exact Nat.sInf_le ⟨D, hD⟩
  · apply le_csInf
    · exact ⟨k, D, hD⟩
    · rintro _ ⟨D', rfl⟩
      exact hL D'

/-- OPEN CORE (the only gap): the Zarankiewicz conjecture in drawing form for 3 <= m <= n:
an optimal drawing exists (upper bound) and every drawing has at least that many crossings
(lower bound). The case n < m is recovered below from the symmetry crK_comm. -/
lemma core (m n : ℕ) (hm : 3 ≤ m) (hmn : m ≤ n) :
    (∃ D : Drawing m n, D.crossings = (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2)) ∧
    (∀ D : Drawing m n, (m / 2) * ((m - 1) / 2) * (n / 2) * ((n - 1) / 2) ≤ D.crossings) := by
  sorry

/-- arcs of the swapped drawing: reversed parametrisation -/
noncomputable def swapArc {m n : ℕ} (D : Drawing m n) (e : Fin n × Fin m) (t : unitInterval) :
    Plane :=
  D.arc e.swap (unitInterval.symm t)

lemma range_swapArc {m n : ℕ} (D : Drawing m n) (e : Fin n × Fin m) :
    Set.range (swapArc D e) = Set.range (D.arc e.swap) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp [swapArc]⟩

/-- a drawing of K_{m,n} read as a drawing of K_{n,m} -/
noncomputable def swapD {m n : ℕ} (D : Drawing m n) : Drawing n m where
  pos := D.pos ∘ Sum.swap
  pos_inj := D.pos_inj.comp Sum.swap_leftInverse.injective
  arc := swapArc D
  arc_cont := fun e => (D.arc_cont e.swap).comp unitInterval.continuous_symm
  arc_inj := by
    intro e t t' h
    have h1 := D.arc_inj e.swap h
    have h2 := congrArg unitInterval.symm h1
    simpa using h2
  arc_zero := by
    intro e
    show D.arc e.swap (unitInterval.symm 0) = D.pos (Sum.inr e.1)
    rw [unitInterval.symm_zero]
    exact D.arc_one e.swap
  arc_one := by
    intro e
    show D.arc e.swap (unitInterval.symm 1) = D.pos (Sum.inl e.2)
    rw [unitInterval.symm_one]
    exact D.arc_zero e.swap
  no_vertex := by
    intro e v hv1 hv2
    rw [range_swapArc]
    apply D.no_vertex e.swap v.swap
    · intro h
      apply hv2
      have h5 := congrArg Sum.swap h
      simpa using h5
    · intro h
      apply hv1
      have h5 := congrArg Sum.swap h
      simpa using h5
  adjacent_meet := by
    intro e e' hne h1
    rw [range_swapArc, range_swapArc]
    exact D.adjacent_meet' e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
  adjacent_meet' := by
    intro e e' hne h1
    rw [range_swapArc, range_swapArc]
    exact D.adjacent_meet e.swap e'.swap (fun h => hne (Prod.swap_injective h)) h1
  nonadjacent_meet := by
    intro e e' hadj
    rw [range_swapArc, range_swapArc]
    apply D.nonadjacent_meet e.swap e'.swap
    intro h
    apply hadj
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  no_triple := by
    intro p hp e₁ e₂ e₃ h1 h2 h3
    rw [range_swapArc] at h1 h2 h3
    have hp' : p ∉ Set.range D.pos := by
      rintro ⟨v, hv⟩
      apply hp
      refine ⟨v.swap, ?_⟩
      rw [Function.comp_apply, Sum.swap_swap]
      exact hv
    rcases D.no_triple p hp' e₁.swap e₂.swap e₃.swap h1 h2 h3 with h | h | h
    · left
      exact Prod.swap_injective h
    · right
      left
      exact Prod.swap_injective h
    · right
      right
      exact Prod.swap_injective h

lemma swap_pred {m n : ℕ} (D : Drawing m n) (p : (Fin n × Fin m) × (Fin n × Fin m)) :
    (¬ Adjacent p.1 p.2 ∧
      (Set.range (swapArc D p.1) ∩ Set.range (swapArc D p.2)).Nonempty) ↔
    (¬ Adjacent p.1.swap p.2.swap ∧
      (Set.range (D.arc p.1.swap) ∩ Set.range (D.arc p.2.swap)).Nonempty) := by
  rw [range_swapArc, range_swapArc]
  have hA : Adjacent p.1 p.2 ↔ Adjacent p.1.swap p.2.swap := by
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
    · intro h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl h
  rw [hA]

open Classical in
lemma swap_crossings {m n : ℕ} (D : Drawing m n) : (swapD D).crossings = D.crossings := by
  unfold Drawing.crossings
  have key : ∀ a b : ℕ, a = b → a / 2 = b / 2 := by
    intro a b h
    rw [h]
  apply key
  apply Finset.card_bij (fun p _ => (p.1.swap, p.2.swap))
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_univ _, (swap_pred D p).mp hp.2⟩
  · intro p _ q _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.swap_injective h1) (Prod.swap_injective h2)
  · intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨(q.1.swap, q.2.swap), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (swap_pred D (q.1.swap, q.2.swap)).mpr ?_⟩
      simpa using hq.2
    · simp

/-- symmetry of the crossing number -/
lemma crK_comm (m n : ℕ) : crK m n = crK n m := by
  unfold crK
  have hr : Set.range (Drawing.crossings (m := m) (n := n)) =
      Set.range (Drawing.crossings (m := n) (n := m)) := by
    ext k
    constructor
    · rintro ⟨D, rfl⟩
      exact ⟨swapD D, swap_crossings D⟩
    · rintro ⟨D, rfl⟩
      exact ⟨swapD D, swap_crossings D⟩
  rw [hr]

end OMA.ZarPartial

theorem OMA.solution : type_of% @OMA.S_opg_the_crossing_number_of_the_complete_bipartite_graph.main := by
  intro m n
  by_cases hm : m ≤ 1
  · exact OMA.ZarPartial.crK_left_le_one hm
  by_cases hn : n ≤ 1
  · exact OMA.ZarPartial.crK_right_le_one hn
  by_cases hm2 : m = 2
  · subst hm2
    rw [OMA.ZarPartial.crK_two_left]
    norm_num
  by_cases hn2 : n = 2
  · subst hn2
    rw [OMA.ZarPartial.crK_two_right]
    norm_num
  · have hm3 : 3 ≤ m := by omega
    have hn3 : 3 ≤ n := by omega
    rcases le_total m n with hmn | hnm
    · exact OMA.ZarPartial.crK_eq_of_core (OMA.ZarPartial.core m n hm3 hmn).1
        (OMA.ZarPartial.core m n hm3 hmn).2
    · rw [OMA.ZarPartial.crK_comm m n,
        OMA.ZarPartial.crK_eq_of_core (OMA.ZarPartial.core n m hn3 hnm).1
          (OMA.ZarPartial.core n m hn3 hnm).2]
      ring
