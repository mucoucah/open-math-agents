import OMAStatements.S_erdos_475
-- Problem: Erdős Problem 475
-- Upstream: formal-conjectures statements/erdos-475.lean:0 (declaration OMA.S_erdos_475.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- STATUS: Graham rearrangement conjecture for all primes (open in general, see
-- erdosproblems.com/475). Proved here: sets with at most six elements (sol_small,
-- sol_six) and sets with at least p - 2 elements (sol_large, geometric orderings
-- along a primitive root). One open lemma remains: OMA.E475.core_open
-- (7 <= card <= p - 3, normalised by a dilation to contain 1, p >= 11).
-- Side results: strong_sol_small and exists_strong_three/four/five (the strong
-- form, all initial sums distinct and nonzero, for at most five elements with
-- nonzero total), scaling symmetry (sol_scale), the strong-form equivalence and
-- reduction (sol_iff_strong, sol_of_strong_pred), rectifiable sets
-- (sol_of_dilate_val_sum_lt), geometric progressions with at most one further
-- element (sol_geometric, sol_geometric_insert), all primes below 11
-- (sol_prime_lt_eleven).
-- No external Lean source was used. The proved cases are known in the literature
-- (card = p - 1 is due to Graham; small sets: Costa and Pellegrini 2020 and the
-- references there); the proofs here are direct case analyses.

namespace OMA.E475

open OMA.S_erdos_475

/-- Strong validity: all initial-segment sums, including the empty one, are distinct. -/
def StrongValid {p : ℕ} (l : List (ZMod p)) : Prop :=
  ∀ m₁ m₂ : ℕ, m₁ ≤ l.length → m₂ ≤ l.length → (l.take m₁).sum = (l.take m₂).sum → m₁ = m₂

/-- Putting any element in front of a strongly valid list gives a valid ordering. -/
lemma valid_cons {p : ℕ} (x : ZMod p) (l : List (ZMod p)) (h : StrongValid l) :
    IsValidOrdering (x :: l) := by
  intro m₁ m₂ h1 h1' h2 h2' he
  obtain ⟨k₁, rfl⟩ : ∃ k, m₁ = k + 1 := ⟨m₁ - 1, by omega⟩
  obtain ⟨k₂, rfl⟩ : ∃ k, m₂ = k + 1 := ⟨m₂ - 1, by omega⟩
  simp only [List.take_succ_cons, List.sum_cons, List.length_cons] at he h1' h2'
  have := h k₁ k₂ (by omega) (by omega) (add_left_cancel he)
  omega

/-- Conversely, the tail of a valid ordering is strongly valid. -/
lemma strongValid_of_valid_cons {p : ℕ} (x : ZMod p) (l : List (ZMod p))
    (h : IsValidOrdering (x :: l)) : StrongValid l := by
  intro m₁ m₂ h1 h2 he
  have := h (m₁ + 1) (m₂ + 1) (by omega) (by simpa using h1) (by omega) (by simpa using h2)
    (by simp only [List.take_succ_cons, List.sum_cons, he])
  omega

/-- The target for a finset follows from a valid ordering of any rearrangement of its list. -/
lemma sol_of_perm {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) (hp : l.Perm A.toList)
    (hv : IsValidOrdering l) :
    ∃ l' : List (ZMod p), l'.Nodup ∧ l'.toFinset = A ∧ IsValidOrdering l' :=
  ⟨l, hp.nodup_iff.mpr A.nodup_toList,
    by rw [List.toFinset_eq_of_perm _ _ hp, Finset.toList_toFinset], hv⟩

/-- The target for a finset follows from a duplicate-free valid list with the same elements. -/
lemma sol_of_list {p : ℕ} (A : Finset (ZMod p)) (l : List (ZMod p)) (hn : l.Nodup)
    (hA : l.toFinset = A) (hv : IsValidOrdering l) :
    ∃ l' : List (ZMod p), l'.Nodup ∧ l'.toFinset = A ∧ IsValidOrdering l' :=
  ⟨l, hn, hA, hv⟩

/-- Sum of an initial segment of a geometric list, cleared of denominators. -/
lemma geom_take_sum {p : ℕ} (x g : ZMod p) (t m : ℕ) (hm : m ≤ t) :
    (((List.range t).map (fun k => x * g ^ k)).take m).sum * (g - 1) = x * (g ^ m - 1) := by
  induction m with
  | zero => simp
  | succ i ih =>
    have hi : i < ((List.range t).map (fun k => x * g ^ k)).length := by simp; omega
    rw [List.sum_take_succ _ _ hi, add_mul, ih (by omega)]
    simp only [List.getElem_map, List.getElem_range]
    ring

/-- Distinct small powers of g differ. -/
lemma pow_inj_aux {p : ℕ} [Fact p.Prime] (g : ZMod p) (t i j : ℕ) (hg0 : g ≠ 0)
    (hord : ∀ m, 1 ≤ m → m < t → g ^ m ≠ 1) (hij : i < j) (hjt : j - i < t) :
    g ^ i ≠ g ^ j := by
  intro he
  have hs : g ^ j = g ^ i * g ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [hs] at he
  have h1 : g ^ (j - i) = 1 :=
    (mul_left_cancel₀ (pow_ne_zero i hg0) (he.symm.trans (mul_one _).symm))
  exact hord (j - i) (by omega) hjt h1

/-- A geometric list x, x g, ..., x g^(t-1) is a valid ordering when x ≠ 0, g ≠ 0 and
g^m ≠ 1 for 1 ≤ m < t. -/
lemma valid_geometric {p : ℕ} [Fact p.Prime] (x g : ZMod p) (t : ℕ) (hx : x ≠ 0) (hg0 : g ≠ 0)
    (hord : ∀ m, 1 ≤ m → m < t → g ^ m ≠ 1) :
    IsValidOrdering ((List.range t).map (fun k => x * g ^ k)) := by
  intro m₁ m₂ h1 h1' h2 h2' he
  simp only [List.length_map, List.length_range] at h1' h2'
  have e1 := geom_take_sum x g t m₁ h1'
  have e2 := geom_take_sum x g t m₂ h2'
  rw [he, e2] at e1
  have hgm : g ^ m₂ = g ^ m₁ := by
    have := mul_left_cancel₀ hx e1
    linear_combination this
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact pow_inj_aux g t m₁ m₂ hg0 hord hlt (by omega) hgm.symm
  · exact pow_inj_aux g t m₂ m₁ hg0 hord hlt (by omega) hgm

/-- The same geometric list has no repeated entries. -/
lemma nodup_geometric {p : ℕ} [Fact p.Prime] (x g : ZMod p) (t : ℕ) (hx : x ≠ 0) (hg0 : g ≠ 0)
    (hord : ∀ m, 1 ≤ m → m < t → g ^ m ≠ 1) :
    ((List.range t).map (fun k => x * g ^ k)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hgm : g ^ i = g ^ j := mul_left_cancel₀ hx hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact pow_inj_aux g t i j hg0 hord hlt (by omega) hgm
  · exact pow_inj_aux g t j i hg0 hord hlt (by omega) hgm.symm

/-- A primitive root: a nonzero g with g^m ≠ 1 for 1 ≤ m < p - 1. -/
lemma exists_primitive (p : ℕ) [Fact p.Prime] :
    ∃ g : ZMod p, g ≠ 0 ∧ ∀ m, 1 ≤ m → m < p - 1 → g ^ m ≠ 1 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨u, u.ne_zero, fun m h1 h2 h => ?_⟩
  apply pow_ne_one_of_lt_orderOf (x := u) (n := m) (by omega) (by omega)
  ext
  simp [h]

/-- Near-full sets: Graham's case card = p - 1 and the case card = p - 2. -/
theorem sol_large (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : p - 2 ≤ A.card) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  obtain ⟨g, hg0, hord⟩ := exists_primitive p
  have hsub : A ⊆ Finset.univ.erase 0 := fun a ha =>
    Finset.mem_erase.2 ⟨hA a ha, Finset.mem_univ _⟩
  have hcardU : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hle : A.card ≤ p - 1 := hcardU ▸ Finset.card_le_card hsub
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ x : ZMod p, x ≠ 0 → (∀ k, k < A.card → x * g ^ k ∈ A) →
      ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
    intro x hx hmem
    have hordt : ∀ m, 1 ≤ m → m < A.card → g ^ m ≠ 1 := fun m a b => hord m a (by omega)
    have hnd := nodup_geometric x g A.card hx hg0 hordt
    refine ⟨_, hnd, ?_, valid_geometric x g A.card hx hg0 hordt⟩
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [List.mem_toFinset, List.mem_map, List.mem_range] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      exact hmem k hk
    · rw [List.toFinset_card_of_nodup hnd]
      simp
  rcases (show A.card = p - 1 ∨ A.card = p - 2 by omega) with hc | hc
  · have hAU : A = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by omega)
    apply key 1 one_ne_zero
    intro k _
    rw [hAU, Finset.mem_erase]
    exact ⟨mul_ne_zero one_ne_zero (pow_ne_zero _ hg0), Finset.mem_univ _⟩
  · have hsd : ((Finset.univ.erase (0 : ZMod p)) \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hsd
    have hyy : y ∈ (Finset.univ.erase (0 : ZMod p)) \ A := by rw [hy]; simp
    rw [Finset.mem_sdiff, Finset.mem_erase] at hyy
    apply key (y * g) (mul_ne_zero hyy.1.1 hg0)
    intro k hk
    by_contra hn
    have hm : y * g * g ^ k ∈ (Finset.univ.erase (0 : ZMod p)) \ A := by
      rw [Finset.mem_sdiff, Finset.mem_erase]
      exact ⟨⟨mul_ne_zero (mul_ne_zero hyy.1.1 hg0) (pow_ne_zero _ hg0), Finset.mem_univ _⟩, hn⟩
    rw [hy, Finset.mem_singleton] at hm
    have hgk : g ^ (k + 1) = 1 := by
      have e : y * g ^ (k + 1) = y * 1 := by
        rw [pow_succ', mul_one, ← mul_assoc]; exact hm
      exact mul_left_cancel₀ hyy.1.1 e
    exact hord (k + 1) (by omega) (by omega) hgk

lemma strongValid_nil {p : ℕ} : StrongValid ([] : List (ZMod p)) := by
  intro m₁ m₂ h1 h2 _
  simp at h1 h2
  omega

/-- Explicit strongly valid lists of length one to four. -/
lemma strongValid_one {p : ℕ} (a : ZMod p) (ha : a ≠ 0) : StrongValid [a] := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_cons, List.length_nil] at h1 h2
  interval_cases m₁ <;> interval_cases m₂ <;> simp at he ⊢ <;>
    first
      | exact ha (by linear_combination he)
      | exact ha (by linear_combination -he)

lemma strongValid_two {p : ℕ} (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    StrongValid [a, b] := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_cons, List.length_nil] at h1 h2
  interval_cases m₁ <;> interval_cases m₂ <;> simp at he ⊢ <;>
    first
      | exact ha (by linear_combination he)
      | exact ha (by linear_combination -he)
      | exact hb (by linear_combination he)
      | exact hb (by linear_combination -he)
      | exact hab (by linear_combination he)
      | exact hab (by linear_combination -he)

lemma strongValid_three {p : ℕ} (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (habc : a + b + c ≠ 0) : StrongValid [a, b, c] := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_cons, List.length_nil] at h1 h2
  interval_cases m₁ <;> interval_cases m₂ <;> simp at he ⊢ <;>
    first
      | exact ha (by linear_combination he)
      | exact ha (by linear_combination -he)
      | exact hb (by linear_combination he)
      | exact hb (by linear_combination -he)
      | exact hc (by linear_combination he)
      | exact hc (by linear_combination -he)
      | exact hab (by linear_combination he)
      | exact hab (by linear_combination -he)
      | exact hbc (by linear_combination he)
      | exact hbc (by linear_combination -he)
      | exact habc (by linear_combination he)
      | exact habc (by linear_combination -he)

lemma strongValid_four {p : ℕ} (a b c d : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0) (habc : a + b + c ≠ 0)
    (hbcd : b + c + d ≠ 0) (habcd : a + b + c + d ≠ 0) : StrongValid [a, b, c, d] := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_cons, List.length_nil] at h1 h2
  interval_cases m₁ <;> interval_cases m₂ <;> simp at he ⊢ <;>
    first
      | exact ha (by linear_combination he)
      | exact ha (by linear_combination -he)
      | exact hb (by linear_combination he)
      | exact hb (by linear_combination -he)
      | exact hc (by linear_combination he)
      | exact hc (by linear_combination -he)
      | exact hd (by linear_combination he)
      | exact hd (by linear_combination -he)
      | exact hab (by linear_combination he)
      | exact hab (by linear_combination -he)
      | exact hbc (by linear_combination he)
      | exact hbc (by linear_combination -he)
      | exact hcd (by linear_combination he)
      | exact hcd (by linear_combination -he)
      | exact habc (by linear_combination he)
      | exact habc (by linear_combination -he)
      | exact hbcd (by linear_combination he)
      | exact hbcd (by linear_combination -he)
      | exact habcd (by linear_combination he)
      | exact habcd (by linear_combination -he)

/-- Three distinct nonzero elements with nonzero sum can be strongly ordered. -/
lemma exists_strong_three {p : ℕ} (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hs : a + b + c ≠ 0) :
    ∃ l : List (ZMod p), l.Perm [a, b, c] ∧ StrongValid l := by
  by_cases h1 : a + b = 0
  · refine ⟨[a, c, b], (List.Perm.swap b c []).cons a, strongValid_three a c b ha hc hb ?_ ?_ ?_⟩
    · intro h; apply hbc; linear_combination h1 - h
    · intro h; apply hac; linear_combination h1 - h
    · intro h; apply hs; linear_combination h
  · by_cases h2 : b + c = 0
    · refine ⟨[b, a, c], List.Perm.swap a b [c], strongValid_three b a c hb ha hc ?_ ?_ ?_⟩
      · intro h; apply h1; linear_combination h
      · intro h; apply hab; linear_combination h - h2
      · intro h; apply hs; linear_combination h
    · exact ⟨[a, b, c], List.Perm.refl _, strongValid_three a b c ha hb hc h1 h2 hs⟩

lemma perm_of_nodup_mem {p : ℕ} {l₁ l₂ : List (ZMod p)} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ :=
  (List.perm_ext_iff_of_nodup h1 h2).2 h

lemma exists_strong_four_aux {p : ℕ} (a b c d : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hs : a + b + c + d ≠ 0) (h0 : a + b + c = 0) :
    ∃ l : List (ZMod p), l.Perm [a, b, c, d] ∧ StrongValid l := by
  have hba := hab.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  have hab' : a + b ≠ 0 := fun h => hc (by linear_combination h0 - h)
  have hac' : a + c ≠ 0 := fun h => hb (by linear_combination h0 - h)
  have hbc' : b + c ≠ 0 := fun h => ha (by linear_combination h0 - h)
  have habd : a + b + d ≠ 0 := fun h => hcd (by linear_combination h0 - h)
  have hacd : a + c + d ≠ 0 := fun h => hbd (by linear_combination h0 - h)
  have hbcd : b + c + d ≠ 0 := fun h => had (by linear_combination h0 - h)
  by_cases e1 : d + a = 0
  · refine ⟨[b, d, c, a], perm_of_nodup_mem (by simp [*]) (by simp [*])
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four b d c a hb hd hc ha ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro h; apply hab; linear_combination e1 - h
    · intro h; apply hac; linear_combination e1 - h
    · intro h; apply hac'; linear_combination h
    · intro h; apply hbcd; linear_combination h
    · intro h; apply hacd; linear_combination h
    · intro h; apply hs; linear_combination h
  · by_cases e2 : d + b = 0
    · refine ⟨[a, d, c, b], perm_of_nodup_mem (by simp [*]) (by simp [*])
        (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four a d c b ha hd hc hb ?_ ?_ ?_ ?_ ?_ ?_⟩
      · intro h; apply e1; linear_combination h
      · intro h; apply hbc; linear_combination e2 - h
      · intro h; apply hbc'; linear_combination h
      · intro h; apply hacd; linear_combination h
      · intro h; apply hbcd; linear_combination h
      · intro h; apply hs; linear_combination h
    · refine ⟨[a, d, b, c], perm_of_nodup_mem (by simp [*]) (by simp [*])
        (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four a d b c ha hd hb hc ?_ ?_ ?_ ?_ ?_ ?_⟩
      · intro h; apply e1; linear_combination h
      · exact e2
      · exact hbc'
      · intro h; apply habd; linear_combination h
      · intro h; apply hbcd; linear_combination h
      · intro h; apply hs; linear_combination h

lemma nodup4 {p : ℕ} {a b c d : ZMod p} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : [a, b, c, d].Nodup := by
  simp [hab, hac, had, hbc, hbd, hcd]

/-- Four distinct nonzero elements with nonzero sum can be strongly ordered. -/
lemma exists_strong_four {p : ℕ} (a b c d : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hs : a + b + c + d ≠ 0) :
    ∃ l : List (ZMod p), l.Perm [a, b, c, d] ∧ StrongValid l := by
  have hba := hab.symm
  have hca := hac.symm
  have hda := had.symm
  have hcb := hbc.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  by_cases t1 : a + b + c = 0
  · exact exists_strong_four_aux a b c d ha hb hc hd hab hac had hbc hbd hcd hs t1
  by_cases t2 : a + b + d = 0
  · obtain ⟨l, hl, hv⟩ := exists_strong_four_aux a b d c ha hb hd hc hab had hac hbd hbc hdc
      (fun h => hs (by linear_combination h)) t2
    exact ⟨l, hl.trans (perm_of_nodup_mem (nodup4 hab had hac hbd hbc hdc) (nodup4 hab hac had hbc hbd hcd)
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto)), hv⟩
  by_cases t3 : a + c + d = 0
  · obtain ⟨l, hl, hv⟩ := exists_strong_four_aux a c d b ha hc hd hb hac had hab hcd hcb hdb
      (fun h => hs (by linear_combination h)) t3
    exact ⟨l, hl.trans (perm_of_nodup_mem (nodup4 hac had hab hcd hcb hdb) (nodup4 hab hac had hbc hbd hcd)
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto)), hv⟩
  by_cases t4 : b + c + d = 0
  · obtain ⟨l, hl, hv⟩ := exists_strong_four_aux b c d a hb hc hd ha hbc hbd hba hcd hca hda
      (fun h => hs (by linear_combination h)) t4
    exact ⟨l, hl.trans (perm_of_nodup_mem (nodup4 hbc hbd hba hcd hca hda) (nodup4 hab hac had hbc hbd hcd)
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto)), hv⟩
  by_cases u1 : a + b = 0 ∨ c + d = 0
  · have k1 : c + a ≠ 0 ∧ a + d ≠ 0 ∧ d + b ≠ 0 := by
      rcases u1 with u | u
      · refine ⟨fun h => hbc (by linear_combination u - h), fun h => hbd (by linear_combination u - h),
          fun h => had (by linear_combination u - h)⟩
      · refine ⟨fun h => had (by linear_combination h - u), fun h => hac (by linear_combination h - u),
          fun h => hbc (by linear_combination h - u)⟩
    refine ⟨[c, a, d, b], perm_of_nodup_mem (nodup4 hca hcd hcb had hab hdb) (nodup4 hab hac had hbc hbd hcd)
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four c a d b hc ha hd hb k1.1 k1.2.1 k1.2.2 ?_ ?_ ?_⟩
    · intro h; apply t3; linear_combination h
    · intro h; apply t2; linear_combination h
    · intro h; apply hs; linear_combination h
  rw [not_or] at u1
  by_cases u2 : a + c = 0 ∨ b + d = 0
  · have k2 : a + d ≠ 0 := by
      rcases u2 with u | u
      · exact fun h => hcd (by linear_combination u - h)
      · exact fun h => hab (by linear_combination h - u)
    refine ⟨[b, a, d, c], perm_of_nodup_mem (nodup4 hba hbd hbc had hac hdc) (nodup4 hab hac had hbc hbd hcd)
      (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four b a d c hb ha hd hc ?_ k2 ?_ ?_ ?_ ?_⟩
    · intro h; apply u1.1; linear_combination h
    · intro h; apply u1.2; linear_combination h
    · intro h; apply t2; linear_combination h
    · intro h; apply t3; linear_combination h
    · intro h; apply hs; linear_combination h
  rw [not_or] at u2
  refine ⟨[a, b, d, c], perm_of_nodup_mem (nodup4 hab had hac hbd hbc hdc) (nodup4 hab hac had hbc hbd hcd)
    (by intro x; simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * -; tauto), strongValid_four a b d c ha hb hd hc u1.1 u2.2 ?_ t2 ?_ ?_⟩
  · intro h; apply u1.2; linear_combination h
  · intro h; apply t4; linear_combination h
  · intro h; apply hs; linear_combination h

/-- Small sets: at most five elements. -/
theorem sol_small (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : A.card ≤ 5) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have hn := A.nodup_toList
  have hlen := A.length_toList
  have hmem : ∀ x ∈ A.toList, x ≠ 0 := fun x hx => hA x (Finset.mem_toList.1 hx)
  rcases hL : A.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, tl⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hn hlen hmem
  · exact sol_of_perm A [] (by rw [hL]) (fun m₁ m₂ h1 h1' _ _ _ => by simp at h1'; omega)
  · exact sol_of_perm A [a] (by rw [hL]) (valid_cons a [] strongValid_nil)
  · have hb := hmem b (by simp)
    exact sol_of_perm A [a, b] (by rw [hL]) (valid_cons a [b] (strongValid_one b hb))
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    by_cases hbc' : b + c = 0
    · exact sol_of_perm A (b :: [a, c]) (by rw [hL]; exact List.Perm.swap a b [c])
        (valid_cons _ _ (strongValid_two a c ha hc (fun h => hab (by linear_combination h - hbc'))))
    · exact sol_of_perm A (a :: [b, c]) (by rw [hL]) (valid_cons _ _ (strongValid_two b c hb hc hbc'))
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have had : a ≠ d := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    have hbd : b ≠ d := by intro h; subst h; simp at hn
    have hcd : c ≠ d := by intro h; subst h; simp at hn
    by_cases hs : b + c + d = 0
    · obtain ⟨l, hl, hv⟩ := exists_strong_three a c d ha hc hd hac had hcd
        (fun h => hab (by linear_combination h - hs))
      exact sol_of_perm A (b :: l) (by rw [hL]; exact (hl.cons b).trans (List.Perm.swap a b [c, d]))
        (valid_cons b l hv)
    · obtain ⟨l, hl, hv⟩ := exists_strong_three b c d hb hc hd hbc hbd hcd hs
      exact sol_of_perm A (a :: l) (by rw [hL]; exact hl.cons a) (valid_cons a l hv)
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    have he := hmem e (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have had : a ≠ d := by intro h; subst h; simp at hn
    have hae : a ≠ e := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    have hbd : b ≠ d := by intro h; subst h; simp at hn
    have hbe : b ≠ e := by intro h; subst h; simp at hn
    have hcd : c ≠ d := by intro h; subst h; simp at hn
    have hce : c ≠ e := by intro h; subst h; simp at hn
    have hde : d ≠ e := by intro h; subst h; simp at hn
    by_cases hs : b + c + d + e = 0
    · obtain ⟨l, hl, hv⟩ := exists_strong_four a c d e ha hc hd he hac had hae hcd hce hde
        (fun h => hab (by linear_combination h - hs))
      exact sol_of_perm A (b :: l)
        (by rw [hL]; exact (hl.cons b).trans (List.Perm.swap a b [c, d, e]))
        (valid_cons b l hv)
    · obtain ⟨l, hl, hv⟩ := exists_strong_four b c d e hb hc hd he hbc hbd hbe hcd hce hde hs
      exact sol_of_perm A (a :: l) (by rw [hL]; exact hl.cons a) (valid_cons a l hv)
  · simp at hlen
    omega

/-- Prepending an element to a strongly valid list, when every new initial sum is nonzero. -/
lemma strongValid_cons {p : ℕ} (x : ZMod p) (l : List (ZMod p)) (h : StrongValid l)
    (hx : ∀ m : ℕ, m ≤ l.length → x + (l.take m).sum ≠ 0) : StrongValid (x :: l) := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_cons] at h1 h2
  rcases m₁ with _ | k₁ <;> rcases m₂ with _ | k₂
  · rfl
  · simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons] at he
    exact absurd he.symm (hx k₂ (by omega))
  · simp only [List.take_zero, List.sum_nil, List.take_succ_cons, List.sum_cons] at he
    exact absurd he (hx k₁ (by omega))
  · simp only [List.take_succ_cons, List.sum_cons] at he
    have := h k₁ k₂ (by omega) (by omega) (add_left_cancel he)
    omega

/-- Explicit strongly valid list of length five: all fifteen consecutive block sums are nonzero. -/
lemma strongValid_five {p : ℕ} (a b c d e : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he5 : e ≠ 0) (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (hde : d + e ≠ 0) (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) (hcde : c + d + e ≠ 0)
    (habcd : a + b + c + d ≠ 0) (hbcde : b + c + d + e ≠ 0) (hall : a + b + c + d + e ≠ 0) :
    StrongValid [a, b, c, d, e] := by
  apply strongValid_cons a [b, c, d, e]
    (strongValid_four b c d e hb hc hd he5 hbc hcd hde hbcd hcde hbcde)
  intro m hm
  simp only [List.length_cons, List.length_nil] at hm
  interval_cases m
  · simpa using ha
  · simpa using hab
  · simpa [add_assoc] using habc
  · simpa [add_assoc] using habcd
  · simpa [add_assoc] using hall

lemma strong_five_noU_Z {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : a + b + c + d + e ≠ 0)
    (qa : b + c + d + e ≠ 0) (qb : a + c + d + e ≠ 0) (qc : a + b + d + e ≠ 0)
    (qd : a + b + c + e ≠ 0) (qe : a + b + c + d ≠ 0) (hz : a + b = 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases hT : b + d = a + b + c + d + e ∨ a + c = a + b + c + d + e
  · refine ⟨[d, a, e, b, c], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  · refine ⟨[c, a, e, b, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto

lemma strong_five_noU_noZ {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : a + b + c + d + e ≠ 0)
    (qa : b + c + d + e ≠ 0) (qb : a + c + d + e ≠ 0) (qc : a + b + d + e ≠ 0)
    (qd : a + b + c + e ≠ 0) (qe : a + b + c + d ≠ 0)
    (z1 : a + b ≠ 0) (z2 : a + c ≠ 0) (z3 : a + d ≠ 0) (z4 : a + e ≠ 0) (z5 : b + c ≠ 0)
    (z6 : b + d ≠ 0) (z7 : b + e ≠ 0) (z8 : c + d ≠ 0) (z9 : c + e ≠ 0) (z10 : d + e ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases h1 : a + b = a + b + c + d + e ∨ c + d = a + b + c + d + e
  · refine ⟨[a, c, e, b, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  by_cases h2 : a + c = a + b + c + d + e ∨ b + d = a + b + c + d + e
  · refine ⟨[a, b, e, c, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  refine ⟨[b, a, e, c, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, not_false_eq_true, and_true]
    and_intros <;> grind
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    clear * -
    tauto


/-- Five distinct nonzero elements, nonzero total, no element equal to the total
(equivalently no four of them sum to zero): a strongly valid ordering exists. -/
lemma strong_five_noU {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : a + b + c + d + e ≠ 0)
    (qa : b + c + d + e ≠ 0) (qb : a + c + d + e ≠ 0) (qc : a + b + d + e ≠ 0)
    (qd : a + b + c + e ≠ 0) (qe : a + b + c + d ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases y0 : a + b = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z a b c d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y0
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y1 : a + c = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z a c b d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y1
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y2 : a + d = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z a d b c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y2
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y3 : a + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z a e b c d (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y3
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y4 : b + c = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z b c a d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y4
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y5 : b + d = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z b d a c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y5
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y6 : b + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z b e a c d (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y6
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y7 : c + d = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z c d a b e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y7
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y8 : c + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z c e a b d (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y8
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y9 : d + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_noU_Z d e a b c (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y9
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  exact strong_five_noU_noZ a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde hs qa qb qc qd qe y0 y1 y2 y3 y4 y5 y6 y7 y8 y9

lemma strong_five_U_Z {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : a + b + c + d = 0) (hz : a + b = 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases k1 : a + d = e
  · refine ⟨[a, c, e, d, b], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  by_cases k2 : b + c = e
  · refine ⟨[b, d, e, c, a], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  refine ⟨[a, d, e, c, b], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, not_false_eq_true, and_true]
    and_intros <;> grind
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    clear * -
    tauto

lemma strong_five_U_T {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : a + b + c + d = 0) (ht : a + b = e) (hac0 : a + c ≠ 0) (hzb : e + b ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  refine ⟨[a, c, e, b, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, not_false_eq_true, and_true]
    and_intros <;> grind
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    clear * -
    tauto

lemma strong_five_U_none {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : a + b + c + d = 0)
    (z1 : a + b ≠ 0) (z2 : a + c ≠ 0) (z3 : a + d ≠ 0)
    (u1 : a + b ≠ e) (u2 : a + c ≠ e) (u3 : a + d ≠ e) (u4 : b + c ≠ e) (u5 : b + d ≠ e) (u6 : c + d ≠ e) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases k1 : e + b = 0
  · refine ⟨[b, a, e, c, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  by_cases k2 : e + c = 0
  · refine ⟨[a, b, e, d, c], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) (by grind)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, not_false_eq_true, and_true]
      and_intros <;> grind
    · intro x
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      clear * -
      tauto
  refine ⟨[a, b, e, c, d], ?_, ?_, strongValid_five _ _ _ _ _ (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind) (by grind) (by grind)⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, not_false_eq_true, and_true]
    and_intros <;> grind
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    clear * -
    tauto

set_option maxHeartbeats 1000000 in
lemma strong_five_U_noZ {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : a + b + c + d = 0)
    (y0 : a + b ≠ 0) (y1 : a + c ≠ 0) (y2 : a + d ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases t0 : a + b = e
  · by_cases s0 : e + b ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T a b c d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t0 (by grind) s0
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T b a c d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases t1 : a + c = e
  · by_cases s1 : e + c ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T a c b d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t1 (by grind) s1
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T c a b d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases t2 : a + d = e
  · by_cases s2 : e + d ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T a d b c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t2 (by grind) s2
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T d a b c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases t3 : b + c = e
  · by_cases s3 : e + c ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T b c a d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t3 (by grind) s3
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T c b a d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases t4 : b + d = e
  · by_cases s4 : e + d ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T b d a c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t4 (by grind) s4
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T d b a c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases t5 : c + d = e
  · by_cases s5 : e + d ≠ 0
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T c d a b e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) t5 (by grind) s5
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
    · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_T d c a b e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  exact strong_five_U_none a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde h4 y0 y1 y2 t0 t1 t2 t3 t4 t5

/-- Five distinct nonzero elements, nonzero total, the last one equal to the total
(the first four sum to zero): a strongly valid ordering exists. -/
lemma strong_five_U {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : a + b + c + d = 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases y0 : a + b = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_Z a b c d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y0
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y1 : a + c = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_Z a c b d e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y1
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases y2 : a + d = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U_Z a d b c e (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) y2
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  exact strong_five_U_noZ a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde h4 y0 y1 y2

/-- Five distinct nonzero elements with nonzero total can be strongly ordered
(the five-element case of the strong form of the conjecture). -/
lemma exists_strong_five {p : ℕ} (a b c d e : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hs : a + b + c + d + e ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ (∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) ∧
      StrongValid l := by
  by_cases h1 : a + b + c + d = 0
  · exact strong_five_U a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde h1
  by_cases h2 : b + c + d + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U b c d e a hb hc hd he ha hbc hbd hbe hab.symm hcd hce
      hac.symm hde had.symm hae.symm h2
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases h3 : a + c + d + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U a c d e b ha hc hd he hb hac had hae hab hcd hce
      hbc.symm hde hbd.symm hbe.symm h3
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases h4 : a + b + d + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U a b d e c ha hb hd he hc hab had hae hac hbd hbe
      hbc hde hcd.symm hce.symm h4
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  by_cases h5 : a + b + c + e = 0
  · obtain ⟨l, hn, hm, hv⟩ := strong_five_U a b c e d ha hb hc he hd hab hac hae had hbc hbe
      hbd hce hcd hde.symm h5
    exact ⟨l, hn, fun x => (hm x).trans (by clear * -; tauto), hv⟩
  exact strong_five_noU a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde hs
    h2 h3 h4 h5 h1

/-- Sets with exactly six elements. -/
theorem sol_six (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : A.card = 6) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have hn := A.nodup_toList
  have hlen := A.length_toList
  have hmem : ∀ x ∈ A.toList, x ≠ 0 := fun x hx => hA x (Finset.mem_toList.1 hx)
  rcases hL : A.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tl⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hn hlen hmem
  rotate_left 6
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    have he := hmem e (by simp)
    have hf := hmem f (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have had : a ≠ d := by intro h; subst h; simp at hn
    have hae : a ≠ e := by intro h; subst h; simp at hn
    have haf : a ≠ f := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    have hbd : b ≠ d := by intro h; subst h; simp at hn
    have hbe : b ≠ e := by intro h; subst h; simp at hn
    have hbf : b ≠ f := by intro h; subst h; simp at hn
    have hcd : c ≠ d := by intro h; subst h; simp at hn
    have hce : c ≠ e := by intro h; subst h; simp at hn
    have hcf : c ≠ f := by intro h; subst h; simp at hn
    have hde : d ≠ e := by intro h; subst h; simp at hn
    have hdf : d ≠ f := by intro h; subst h; simp at hn
    have hef : e ≠ f := by intro h; subst h; simp at hn
    by_cases hs : b + c + d + e + f = 0
    · have nd : [a, c, d, e, f].Nodup := hn.sublist (.cons_cons a (.cons b (.refl _)))
      obtain ⟨l, hln, hlm, hv⟩ := exists_strong_five a c d e f ha hc hd he hf hac had hae haf
        hcd hce hcf hde hdf hef (fun h => hab (by linear_combination h - hs))
      exact sol_of_perm A (b :: l)
        (by
          rw [hL]
          exact ((perm_of_nodup_mem hln nd (fun x => (hlm x).trans (by simp))).cons b).trans
            (List.Perm.swap a b [c, d, e, f]))
        (valid_cons b l hv)
    · have nd : [b, c, d, e, f].Nodup := (List.nodup_cons.1 hn).2
      obtain ⟨l, hln, hlm, hv⟩ := exists_strong_five b c d e f hb hc hd he hf hbc hbd hbe hbf
        hcd hce hcf hde hdf hef hs
      exact sol_of_perm A (a :: l)
        (by rw [hL]; exact (perm_of_nodup_mem hln nd (fun x => (hlm x).trans (by simp))).cons a)
        (valid_cons a l hv)
  all_goals simp at hlen <;> omega
lemma strong_of_perm {p : ℕ} (B : Finset (ZMod p)) (l : List (ZMod p)) (hp : l.Perm B.toList)
    (hv : StrongValid l) :
    ∃ l' : List (ZMod p), l'.Nodup ∧ l'.toFinset = B ∧ StrongValid l' :=
  ⟨l, hp.nodup_iff.mpr B.nodup_toList,
    by rw [List.toFinset_eq_of_perm _ _ hp, Finset.toList_toFinset], hv⟩

/-- The strong form for small sets (the Alspach-type statement): a set of at most five nonzero
residues with nonzero total has an ordering whose initial sums, the empty one included, are
pairwise distinct. -/
theorem strong_sol_small (p : ℕ) [Fact p.Prime] (B : Finset (ZMod p)) (hB : ∀ b ∈ B, b ≠ 0)
    (hs : ∑ b ∈ B, b ≠ 0) (h : B.card ≤ 5) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = B ∧ StrongValid l := by
  have hn := B.nodup_toList
  have hlen := B.length_toList
  have hmem : ∀ x ∈ B.toList, x ≠ 0 := fun x hx => hB x (Finset.mem_toList.1 hx)
  have hsum : B.toList.sum ≠ 0 := by rw [Finset.sum_toList]; exact hs
  rcases hL : B.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, tl⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hn hlen hmem hsum
  · simp at hsum
  · exact strong_of_perm B [a] (by rw [hL]) (strongValid_one a (hmem a (by simp)))
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    exact strong_of_perm B [a, b] (by rw [hL]) (strongValid_two a b ha hb (by simpa using hsum))
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    obtain ⟨l, hl, hv⟩ := exists_strong_three a b c ha hb hc hab hac hbc
      (fun h => hsum (by simp; linear_combination h))
    exact strong_of_perm B l (by rw [hL]; exact hl) hv
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have had : a ≠ d := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    have hbd : b ≠ d := by intro h; subst h; simp at hn
    have hcd : c ≠ d := by intro h; subst h; simp at hn
    obtain ⟨l, hl, hv⟩ := exists_strong_four a b c d ha hb hc hd hab hac had hbc hbd hcd
      (fun h => hsum (by simp; linear_combination h))
    exact strong_of_perm B l (by rw [hL]; exact hl) hv
  · have ha := hmem a (by simp)
    have hb := hmem b (by simp)
    have hc := hmem c (by simp)
    have hd := hmem d (by simp)
    have he := hmem e (by simp)
    have hab : a ≠ b := by intro h; subst h; simp at hn
    have hac : a ≠ c := by intro h; subst h; simp at hn
    have had : a ≠ d := by intro h; subst h; simp at hn
    have hae : a ≠ e := by intro h; subst h; simp at hn
    have hbc : b ≠ c := by intro h; subst h; simp at hn
    have hbd : b ≠ d := by intro h; subst h; simp at hn
    have hbe : b ≠ e := by intro h; subst h; simp at hn
    have hcd : c ≠ d := by intro h; subst h; simp at hn
    have hce : c ≠ e := by intro h; subst h; simp at hn
    have hde : d ≠ e := by intro h; subst h; simp at hn
    obtain ⟨l, hln, hlm, hv⟩ := exists_strong_five a b c d e ha hb hc hd he hab hac had hae hbc
      hbd hbe hcd hce hde (fun h => hsum (by simp; linear_combination h))
    exact strong_of_perm B l
      (by rw [hL]; exact perm_of_nodup_mem hln hn (fun x => (hlm x).trans (by simp))) hv
  · simp at hlen
    omega

lemma take_map_mul_sum {p : ℕ} (c : ZMod p) (l : List (ZMod p)) (m : ℕ) :
    ((l.map (fun x => c * x)).take m).sum = c * (l.take m).sum := by
  induction l generalizing m with
  | nil => simp
  | cons a t ih =>
    cases m with
    | zero => simp
    | succ k => simp [ih, mul_add]

/-- Scaling symmetry: multiplying a valid ordering by a nonzero constant keeps it valid. -/
lemma valid_map_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (l : List (ZMod p))
    (h : IsValidOrdering l) : IsValidOrdering (l.map (fun x => c * x)) := by
  intro m₁ m₂ h1 h1' h2 h2' he
  rw [take_map_mul_sum, take_map_mul_sum] at he
  rw [List.length_map] at h1' h2'
  exact h m₁ m₂ h1 h1' h2 h2' (mul_left_cancel₀ hc he)

/-- Scaling symmetry for strongly valid lists. -/
lemma strongValid_map_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (l : List (ZMod p))
    (h : StrongValid l) : StrongValid (l.map (fun x => c * x)) := by
  intro m₁ m₂ h1' h2' he
  rw [take_map_mul_sum, take_map_mul_sum] at he
  rw [List.length_map] at h1' h2'
  exact h m₁ m₂ h1' h2' (mul_left_cancel₀ hc he)

/-- Scaling reduction: the target for the dilate c A gives the target for A. -/
lemma sol_scale {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (A : Finset (ZMod p))
    (h : ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A.image (fun x => c * x) ∧ IsValidOrdering l) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  obtain ⟨l, hn, hA, hv⟩ := h
  refine ⟨l.map (fun x => c⁻¹ * x), hn.map (mul_right_injective₀ (inv_ne_zero hc)), ?_,
    valid_map_mul c⁻¹ (inv_ne_zero hc) l hv⟩
  ext y
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ l.toFinset := List.mem_toFinset.mpr hz
    rw [hA, Finset.mem_image] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    rw [inv_mul_cancel_left₀ hc]
    exact hw
  · intro hy
    have hz' : c * y ∈ l.toFinset := by
      rw [hA, Finset.mem_image]
      exact ⟨y, hy, rfl⟩
    exact ⟨c * y, List.mem_toFinset.mp hz', inv_mul_cancel_left₀ hc y⟩

/-- The target in strong form: a nonempty set has a valid ordering exactly when, after removing
a suitable first element, the rest has a strongly valid ordering. -/
lemma sol_iff_strong {p : ℕ} (A : Finset (ZMod p)) (hne : A.Nonempty) :
    (∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l) ↔
      ∃ x ∈ A, ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A.erase x ∧ StrongValid l := by
  constructor
  · rintro ⟨l, hn, hA, hv⟩
    cases l with
    | nil =>
      subst hA
      simp at hne
    | cons x t =>
      rw [List.nodup_cons] at hn
      refine ⟨x, ?_, t, hn.2, ?_, strongValid_of_valid_cons x t hv⟩
      · rw [← hA]; simp
      · rw [← hA, List.toFinset_cons]
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
        constructor
        · intro hy
          refine ⟨?_, Or.inr hy⟩
          rintro rfl
          exact hn.1 hy
        · rintro ⟨hne', hy | hy⟩
          · exact absurd hy hne'
          · exact hy
  · rintro ⟨x, hx, l, hn, hA, hv⟩
    refine ⟨x :: l, ?_, ?_, valid_cons x l hv⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hn⟩
      intro hxl
      have : x ∈ A.erase x := by rw [← hA]; exact List.mem_toFinset.mpr hxl
      simp at this
    · rw [List.toFinset_cons, hA, Finset.insert_erase hx]

/-- General reduction from the strong form one size down: if every subset of A with one
element removed and nonzero total has a strongly valid ordering, then A has a valid ordering. -/
lemma sol_of_strong_pred {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (h2 : 2 ≤ A.card)
    (H : ∀ B : Finset (ZMod p), B ⊆ A → B.card + 1 = A.card → ∑ b ∈ B, b ≠ 0 →
      ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = B ∧ StrongValid l) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < A.card by omega)
  have hx : ∃ x ∈ A, ∑ y ∈ A.erase x, y ≠ 0 := by
    by_cases h : ∑ y ∈ A.erase a, y = 0
    · refine ⟨b, hb, fun hb0 => hab ?_⟩
      have e1 := Finset.add_sum_erase A id ha
      have e2 := Finset.add_sum_erase A id hb
      simp only [id] at e1 e2
      rw [h] at e1
      rw [hb0] at e2
      rw [add_zero] at e1 e2
      rw [e1, e2]
    · exact ⟨a, ha, h⟩
  obtain ⟨x, hxA, hx0⟩ := hx
  obtain ⟨l, hl1, hl2, hl3⟩ :=
    H (A.erase x) (Finset.erase_subset x A) (Finset.card_erase_add_one hxA) hx0
  exact (sol_iff_strong A ⟨x, hxA⟩).2 ⟨x, hxA, l, hl1, hl2, hl3⟩
lemma take_val_sum_lt_aux {p : ℕ} (l : List (ZMod p)) (hl : ∀ a ∈ l, a ≠ 0) :
    ∀ m₁ m₂ : ℕ, m₁ < m₂ → m₂ ≤ l.length →
      ((l.take m₁).map ZMod.val).sum < ((l.take m₂).map ZMod.val).sum := by
  induction l with
  | nil => intro m₁ m₂ h1 h2; simp at h2; omega
  | cons x l ih =>
    intro m₁ m₂ h1 h2
    have hx : x ≠ 0 := hl x (by simp)
    have hxp : 0 < x.val := by
      rcases p with _ | p
      · exact Int.natAbs_pos.mpr hx
      · exact (ZMod.val_pos).mpr hx
    obtain ⟨j, rfl⟩ : ∃ j, m₂ = j + 1 := ⟨m₂ - 1, by omega⟩
    rcases m₁ with _ | k
    · simp only [List.take_zero, List.map_nil, List.sum_nil, List.take_succ_cons,
        List.map_cons, List.sum_cons]
      omega
    · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih (fun a ha => hl a (by simp [ha])) k j (by omega) (by simpa using h2)
      omega

lemma take_val_sum_cast {p : ℕ} [NeZero p] (l : List (ZMod p)) (m : ℕ) :
    ((((l.take m).map ZMod.val).sum : ℕ) : ZMod p) = (l.take m).sum := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rcases m with _ | m
    · simp
    · simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih,
        ZMod.natCast_zmod_val]

lemma take_val_sum_le {p : ℕ} (l : List (ZMod p)) (m : ℕ) :
    ((l.take m).map ZMod.val).sum ≤ (l.map ZMod.val).sum := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rcases m with _ | m
    · simp
    · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih m
      omega

lemma valid_of_val_sum_lt {p : ℕ} [NeZero p] (l : List (ZMod p)) (hl : ∀ a ∈ l, a ≠ 0)
    (h : (l.map ZMod.val).sum < p) : IsValidOrdering l := by
  intro m₁ m₂ _ h1 _ h2 he
  have e1 := take_val_sum_cast l m₁
  have e2 := take_val_sum_cast l m₂
  have b1 := take_val_sum_le l m₁
  have b2 := take_val_sum_le l m₂
  have heq : ((l.take m₁).map ZMod.val).sum = ((l.take m₂).map ZMod.val).sum := by
    rw [← e1, ← e2] at he
    have := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  rcases lt_trichotomy m₁ m₂ with hlt | hlt | hlt
  · have := take_val_sum_lt_aux l hl m₁ m₂ hlt h2; omega
  · exact hlt
  · have := take_val_sum_lt_aux l hl m₂ m₁ hlt h1; omega

/-- Sets whose least nonnegative representatives have total below p: every order is valid. -/
lemma sol_of_val_sum_lt {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : ∑ a ∈ A, a.val < p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  refine ⟨A.toList, A.nodup_toList, A.toList_toFinset, ?_⟩
  apply valid_of_val_sum_lt
  · intro a ha; exact hA a (Finset.mem_toList.mp ha)
  · rwa [Finset.sum_map_toList]

/-- Rectifiable sets: some nonzero dilate has least nonnegative representatives of total below p. -/
lemma sol_of_dilate_val_sum_lt {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (c : ZMod p) (hc : c ≠ 0) (h : ∑ a ∈ A, (c * a).val < p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  apply sol_scale c hc A
  apply sol_of_val_sum_lt
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact mul_ne_zero hc (hA a ha)
  · rwa [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hc hxy)]

/-- Geometric progressions x, x g, ..., x g^(t-1) with g^m ≠ 1 for 1 ≤ m < t have a valid ordering. -/
lemma sol_geometric {p : ℕ} [Fact p.Prime] (x g : ZMod p) (t : ℕ) (hx : x ≠ 0) (hg0 : g ≠ 0)
    (hord : ∀ m, 1 ≤ m → m < t → g ^ m ≠ 1) :
    ∃ l : List (ZMod p), l.Nodup ∧
      l.toFinset = ((List.range t).map (fun k => x * g ^ k)).toFinset ∧ IsValidOrdering l :=
  ⟨_, nodup_geometric x g t hx hg0 hord, rfl, valid_geometric x g t hx hg0 hord⟩

/-- Every prime below eleven is completely settled. -/
theorem sol_prime_lt_eleven (p : ℕ) [Fact p.Prime] (hp : p < 11) (A : Finset (ZMod p))
    (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have h10 : p ≠ 10 := by
    intro h
    have hp' : p.Prime := Fact.out
    rw [h] at hp'
    exact absurd hp' (by norm_num)
  by_cases h5 : A.card ≤ 5
  · exact sol_small p A hA h5
  · by_cases h6 : A.card = 6
    · exact sol_six p A hA h6
    · exact sol_large p A hA (by omega)

/-- A geometric list of length t is strongly valid when g^m ≠ 1 for 1 ≤ m ≤ t. -/
lemma strongValid_geometric {p : ℕ} [Fact p.Prime] (x g : ZMod p) (t : ℕ) (hx : x ≠ 0)
    (hg0 : g ≠ 0) (hord : ∀ m, 1 ≤ m → m ≤ t → g ^ m ≠ 1) :
    StrongValid ((List.range t).map (fun k => x * g ^ k)) := by
  intro m₁ m₂ h1 h2 he
  simp only [List.length_map, List.length_range] at h1 h2
  have hord' : ∀ m, 1 ≤ m → m < t + 1 → g ^ m ≠ 1 := fun m a b => hord m a (by omega)
  have e1 := geom_take_sum x g t m₁ h1
  have e2 := geom_take_sum x g t m₂ h2
  rw [he, e2] at e1
  have hgm : g ^ m₂ = g ^ m₁ := by
    have := mul_left_cancel₀ hx e1
    linear_combination this
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact pow_inj_aux g (t + 1) m₁ m₂ hg0 hord' hlt (by omega) hgm.symm
  · exact pow_inj_aux g (t + 1) m₂ m₁ hg0 hord' hlt (by omega) hgm

/-- A geometric progression plus one arbitrary further element has a valid ordering. -/
lemma sol_geometric_insert {p : ℕ} [Fact p.Prime] (x g y : ZMod p) (t : ℕ) (hx : x ≠ 0)
    (hg0 : g ≠ 0) (hord : ∀ m, 1 ≤ m → m ≤ t → g ^ m ≠ 1)
    (hy : y ∉ (List.range t).map (fun k => x * g ^ k)) :
    ∃ l : List (ZMod p), l.Nodup ∧
      l.toFinset = insert y ((List.range t).map (fun k => x * g ^ k)).toFinset ∧
      IsValidOrdering l := by
  refine ⟨y :: (List.range t).map (fun k => x * g ^ k),
    List.nodup_cons.2 ⟨hy, nodup_geometric x g t hx hg0 (fun m a b => hord m a (by omega))⟩,
    by simp, valid_cons y _ (strongValid_geometric x g t hx hg0 hord)⟩

/-- A case of card = p - 3: the two missing nonzero residues are u and u g^2 for a primitive
root g. Then u g followed by u g^3, ..., u g^(p-2) is a valid ordering. -/
lemma sol_missing_pair_sq {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (g u : ZMod p) (hg0 : g ≠ 0) (hord : ∀ m, 1 ≤ m → m < p - 1 → g ^ m ≠ 1) (hu : u ≠ 0)
    (h5 : 5 ≤ p) (hc : A.card + 3 = p) (hu' : u ∉ A) (hv : u * g ^ 2 ∉ A) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have memU : ∀ j : ℕ, 1 ≤ j → j ≠ 2 → j < p - 1 →
      u * g ^ j ∈ (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g ^ 2)) := by
    intro j h1 h2 h3
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_, mul_ne_zero hu (pow_ne_zero _ hg0)⟩
    · intro e
      have e2 := mul_left_cancel₀ hu e
      rcases Nat.lt_or_gt_of_ne h2 with hlt | hlt
      · exact pow_inj_aux g (p - 1) j 2 hg0 hord hlt (by omega) e2
      · exact pow_inj_aux g (p - 1) 2 j hg0 hord hlt (by omega) e2.symm
    · intro e
      have e2 : u * g ^ j = u * 1 := by rw [mul_one]; exact e
      exact hord j h1 h3 (mul_left_cancel₀ hu e2)
  have hg2 : g ^ 2 ≠ 1 := hord 2 (by omega) (by omega)
  have hcardU : (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g ^ 2)).card = p - 3 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · omega
    · exact Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, mul_ne_zero hu (pow_ne_zero _ hg0)⟩
      intro e
      have e2 : u * g ^ 2 = u * 1 := by rw [mul_one]; exact e
      exact hg2 (mul_left_cancel₀ hu e2)
  have hAU : A ⊆ (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g ^ 2)) := by
    intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun e => hv (e ▸ ha), fun e => hu' (e ▸ ha), hA a ha⟩
  have hAeq : A = (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g ^ 2)) :=
    Finset.eq_of_subset_of_card_le hAU (by omega)
  have hx : u * g ^ 3 ≠ 0 := mul_ne_zero hu (pow_ne_zero 3 hg0)
  have hyL : u * g ∉ (List.range (p - 4)).map (fun k => u * g ^ 3 * g ^ k) := by
    intro hm
    simp only [List.mem_map, List.mem_range] at hm
    obtain ⟨k, hk, e⟩ := hm
    have e2 : u * g ^ (3 + k) = u * g ^ 1 := by rw [pow_add, ← mul_assoc, pow_one]; exact e
    exact pow_inj_aux g (p - 1) 1 (3 + k) hg0 hord (by omega) (by omega)
      (mul_left_cancel₀ hu e2).symm
  obtain ⟨l, hl1, hl2, hl3⟩ := sol_geometric_insert (u * g ^ 3) g (u * g) (p - 4) hx hg0
    (fun m a b => hord m a (by omega)) hyL
  refine ⟨l, hl1, ?_, hl3⟩
  rw [hl2, hAeq]
  have hnd := nodup_geometric (u * g ^ 3) g (p - 4) hx hg0 (fun m a b => hord m a (by omega))
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · have := memU 1 le_rfl (by omega) (by omega)
      rwa [pow_one] at this
    · simp only [List.mem_toFinset, List.mem_map, List.mem_range] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      have := memU (3 + k) (by omega) (by omega) (by omega)
      rwa [pow_add, ← mul_assoc] at this
  · rw [hcardU, Finset.card_insert_of_notMem (by simpa using hyL), List.toFinset_card_of_nodup hnd]
    simp only [List.length_map, List.length_range]
    omega

/-- A case of card = p - 3: the two missing nonzero residues are u and u g for a primitive
root g. Then u g^2, ..., u g^(p-2) is a valid ordering. -/
lemma sol_missing_pair {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (g u : ZMod p) (hg0 : g ≠ 0) (hord : ∀ m, 1 ≤ m → m < p - 1 → g ^ m ≠ 1) (hu : u ≠ 0)
    (h5 : 5 ≤ p) (hc : A.card + 3 = p) (hu' : u ∉ A) (hv : u * g ∉ A) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  have memU : ∀ j : ℕ, 2 ≤ j → j < p - 1 →
      u * g ^ j ∈ (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g)) := by
    intro j h1 h3
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_, mul_ne_zero hu (pow_ne_zero _ hg0)⟩
    · intro e
      have e2 : u * g ^ j = u * g ^ 1 := by rw [pow_one]; exact e
      exact pow_inj_aux g (p - 1) 1 j hg0 hord (by omega) (by omega)
        (mul_left_cancel₀ hu e2).symm
    · intro e
      have e2 : u * g ^ j = u * 1 := by rw [mul_one]; exact e
      exact hord j (by omega) h3 (mul_left_cancel₀ hu e2)
  have hg1 : g ^ 1 ≠ 1 := hord 1 le_rfl (by omega)
  have hcardU : (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g)).card = p - 3 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · omega
    · exact Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, mul_ne_zero hu hg0⟩
      intro e
      have e2 : u * g ^ 1 = u * 1 := by rw [mul_one, pow_one]; exact e
      exact hg1 (mul_left_cancel₀ hu e2)
  have hAU : A ⊆ (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g)) := by
    intro a ha
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun e => hv (e ▸ ha), fun e => hu' (e ▸ ha), hA a ha⟩
  have hAeq : A = (((Finset.univ.erase (0 : ZMod p)).erase u).erase (u * g)) :=
    Finset.eq_of_subset_of_card_le hAU (by omega)
  have hx : u * g ^ 2 ≠ 0 := mul_ne_zero hu (pow_ne_zero 2 hg0)
  have hnd := nodup_geometric (u * g ^ 2) g (p - 3) hx hg0 (fun m a b => hord m a (by omega))
  refine ⟨_, hnd, ?_, valid_geometric (u * g ^ 2) g (p - 3) hx hg0
    (fun m a b => hord m a (by omega))⟩
  rw [hAeq]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    have := memU (2 + k) (by omega) (by omega)
    rwa [pow_add, ← mul_assoc] at this
  · rw [hcardU, List.toFinset_card_of_nodup hnd]
    simp only [List.length_map, List.length_range]
    omega

/-- Sets with at most six elements, in one statement. -/
theorem sol_card_le_six (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : A.card ≤ 6) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  by_cases h5 : A.card ≤ 5
  · exact sol_small p A hA h5
  · exact sol_six p A hA (by omega)

/-- Everything proved outright, in one statement: small sets and near-full sets. -/
theorem sol_of_card (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h : A.card ≤ 6 ∨ p - 2 ≤ A.card) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  rcases h with h | h
  · exact sol_card_le_six p A hA h
  · exact sol_large p A hA h

/-- OPEN CORE: the remaining range of the Graham rearrangement conjecture, after normalising
by a dilation so that 1 lies in the set. -/
theorem core_open (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0)
    (h7 : 7 ≤ A.card) (h2 : A.card + 3 ≤ p) (h1 : (1 : ZMod p) ∈ A) (h11 : 11 ≤ p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  sorry

/-- Glue: every case is either proved above or is the open core. -/
theorem main_all (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  by_cases h5 : A.card ≤ 5
  · exact sol_small p A hA h5
  · by_cases h6 : A.card = 6
    · exact sol_six p A hA h6
    · by_cases hL : p - 2 ≤ A.card
      · exact sol_large p A hA hL
      · have hne : A.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨a, ha⟩ := hne
        have ha0 : a ≠ 0 := hA a ha
        have hinj : Function.Injective (fun x : ZMod p => a⁻¹ * x) :=
          mul_right_injective₀ (inv_ne_zero ha0)
        have hcard : (A.image (fun x => a⁻¹ * x)).card = A.card :=
          Finset.card_image_of_injective A hinj
        have h10 : p ≠ 10 := by
          intro h
          have hp' : p.Prime := Fact.out
          rw [h] at hp'
          exact absurd hp' (by norm_num)
        apply sol_scale a⁻¹ (inv_ne_zero ha0) A
        refine core_open p (A.image (fun x => a⁻¹ * x)) ?_ (by omega) (by omega) ?_ (by omega)
        · intro b hb
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
          exact mul_ne_zero (inv_ne_zero ha0) (hA x hx)
        · exact Finset.mem_image.2 ⟨a, ha, inv_mul_cancel₀ ha0⟩

end OMA.E475

theorem OMA.solution : type_of% @OMA.S_erdos_475.main := by
  intro p _ A hA
  exact OMA.E475.main_all p A hA
