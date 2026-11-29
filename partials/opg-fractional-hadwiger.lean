import OMAStatements.S_opg_fractional_hadwiger

-- Problem: Fractional Hadwiger
-- Upstream: formal-conjectures statements/opg-fractional-hadwiger.lean:0 (declaration OMA.S_opg_fractional_hadwiger.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- STATUS (fable relay leg 2, 29 Nov 2026): the target below is the affirmative conjecture and is
-- claimed FALSE. CREDIT for that claim: OpenAI, openai/math commit 3344da5 (Apache-2.0),
-- paper: A counterexample to Hadwigers conjecture (23 Sep 2026), lean/docs/157.md,
-- lean/ComparatorChallenges/HadwigerCounterexample.lean and
-- lean/OAI/Combinatorics/HadwigerCounterexample/Main.lean
-- (OAI.HadwigerCounterexample.exists_counterexamples). No Lean from that repository is copied here;
-- only the shape of its clique-minor definition is restated in HasCliqueMinor.
-- The lemmas in namespace OMA.FHBridge are our own and compile. They reduce a disproof of the
-- target to exactly that OpenAI statement (see not_main_of_counterexample).

namespace OMA.FHBridge

open OMA.S_opg_fractional_hadwiger

/-- The singleton weighting is feasible for the covering LP, so the LP value set is nonempty. -/
theorem chif_set_nonempty {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) ∧
      s = ∑ I, w I}.Nonempty := by
  have hw0 : ∀ I : Finset V, (0 : ℝ) ≤ (if I.card = 1 then (1 : ℝ) else 0) := by
    intro I
    split_ifs <;> norm_num
  refine ⟨_, fun I => if I.card = 1 then (1 : ℝ) else 0, hw0, ?_, ?_, rfl⟩
  · intro I hI
    have hc : I.card = 1 := by
      by_contra hne
      exact hI (if_neg hne)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  · intro v
    have hmem : ({v} : Finset V) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
      simp
    have h := Finset.single_le_sum
      (f := fun I : Finset V => if I.card = 1 then (1 : ℝ) else 0)
      (fun I _ => hw0 I) hmem
    simpa using h

/-- Weighted double counting: a feasible weighting of the covering LP has total weight at least
`card V / k` when every independent set has at most `k` vertices. Here `k = 2`. -/
theorem card_le_two_mul_of_feasible {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 2)
    (w : Finset V → ℝ) (hw0 : ∀ I, 0 ≤ w I)
    (hwI : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V))
    (hcov : ∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I) :
    (Fintype.card V : ℝ) ≤ 2 * ∑ I, w I := by
  have h1 : (Fintype.card V : ℝ) ≤
      ∑ v : V, ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (f := fun _ => (1 : ℝ))
      (g := fun v => ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I)
      (fun v _ => hcov v)
    simpa using h
  have h2 : ∑ v : V, ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I
      = ∑ I : Finset V, (I.card : ℝ) * w I := by
    have e1 : ∀ v : V, ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I
        = ∑ I : Finset V, if v ∈ I then w I else 0 := by
      intro v
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [← Finset.sum_filter]
    have e2 : (Finset.univ.filter (fun v : V => v ∈ I)) = I := by
      ext v
      simp
    rw [e2, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∑ I : Finset V, (I.card : ℝ) * w I ≤ ∑ I : Finset V, 2 * w I := by
    refine Finset.sum_le_sum (fun I _ => ?_)
    by_cases hI : w I = 0
    · rw [hI]
      simp
    · have hc : (I.card : ℝ) ≤ 2 := by exact_mod_cast hα I (hwI I hI)
      exact mul_le_mul_of_nonneg_right hc (hw0 I)
  rw [Finset.mul_sum]
  linarith

/-- If every independent set has at most two vertices then `card V / 2 ≤ chif G`. -/
theorem card_le_two_mul_chif {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ 2) :
    (Fintype.card V : ℝ) ≤ 2 * chif G := by
  have hle : (Fintype.card V : ℝ) / 2 ≤ chif G := by
    unfold chif
    refine le_csInf (chif_set_nonempty G) ?_
    rintro s ⟨w, hw0, hwI, hcov, rfl⟩
    have h := card_le_two_mul_of_feasible G hα w hw0 hwI hcov
    linarith
  linarith

/-- Clique minor of order `t` with branch sets given as sets (the shape used by the OpenAI
comparator statement). -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V,
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → ∃ v ∈ B i, ∃ w ∈ B j, G.Adj v w)

/-- The Hadwiger number of the statement file agrees with the set-based one. -/
theorem had_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    had G = sSup {t : ℕ | HasCliqueMinor G t} := by
  unfold had
  congr 1
  ext t
  constructor
  · rintro ⟨f, hc, hd⟩
    refine ⟨fun i => (f i : Set V), hc, ?_, ?_⟩
    · intro i j hij
      exact Finset.disjoint_coe.2 (hd i j hij).1
    · intro i j hij
      obtain ⟨x, hx, y, hy, hxy⟩ := (hd i j hij).2
      exact ⟨x, Finset.mem_coe.2 hx, y, Finset.mem_coe.2 hy, hxy⟩
  · rintro ⟨B, hc, hd, ha⟩
    classical
    refine ⟨fun i => (B i).toFinset, ?_, ?_⟩
    · intro i
      have h : (((B i).toFinset : Finset V) : Set V) = B i := Set.coe_toFinset _
      unfold IsConn
      rw [h]
      exact hc i
    · intro i j hij
      refine ⟨?_, ?_⟩
      · rw [Set.disjoint_toFinset]
        exact hd i j hij
      · obtain ⟨v, hv, w, hw, hvw⟩ := ha i j hij
        exact ⟨v, Set.mem_toFinset.2 hv, w, Set.mem_toFinset.2 hw, hvw⟩

/-- Bridge: a graph on `Fin m` with independence number at most two and Hadwiger number below
`m / 2` refutes part (a), hence the whole target. The hypothesis is a consequence of the OpenAI
statement `exists_counterexamples`. -/
theorem not_main_of_counterexample
    (H : ∃ (m : ℕ) (G : SimpleGraph (Fin m)), G.indepNum ≤ 2 ∧
      ((sSup {t : ℕ | HasCliqueMinor G t} : ℕ) : ℚ) < (m : ℚ) / 2) :
    ¬ (type_of% @OMA.S_opg_fractional_hadwiger.main) := by
  intro hmain
  obtain ⟨m, G, hα, hlt⟩ := H
  have ha := (hmain (Fin m) G).1
  have h1 := card_le_two_mul_chif G (fun I hI => hI.card_le_indepNum.trans hα)
  rw [had_eq] at ha
  rw [Fintype.card_fin] at h1
  have h2 : ((sSup {t : ℕ | HasCliqueMinor G t} : ℕ) : ℝ) < (m : ℝ) / 2 := by
    have h3 := (Rat.cast_lt (K := ℝ)).2 hlt
    push_cast at h3
    exact h3
  linarith

/-- The same bridge with the two-step bound, in the shape of the OpenAI statement
`exists_counterexamples` (its `hadwigerNumber` unfolds to the `sSup` below). -/
theorem not_main_of_openai_shape
    (H : ∀ M : ℕ, ∃ m : ℕ, max M 5 ≤ m ∧ ∃ G : SimpleGraph (Fin m), G.indepNum ≤ 2 ∧
      ((sSup {t : ℕ | HasCliqueMinor G t} : ℕ) : ℚ) < 26 * (m : ℚ) / 75 + 2 / 3 ∧
      26 * (m : ℚ) / 75 + 2 / 3 < (m : ℚ) / 2) :
    ¬ (type_of% @OMA.S_opg_fractional_hadwiger.main) := by
  obtain ⟨m, -, G, hα, h1, h2⟩ := H 0
  exact not_main_of_counterexample ⟨m, G, hα, h1.trans h2⟩

end OMA.FHBridge

theorem OMA.solution : type_of% @OMA.S_opg_fractional_hadwiger.main := by
  sorry
