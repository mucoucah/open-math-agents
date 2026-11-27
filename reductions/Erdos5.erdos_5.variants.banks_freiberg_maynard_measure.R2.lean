import FormalConjectures.ErdosProblems.«5»

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R2 of Erdős Problem 5 — banks freiberg maynard measure
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R2

open Filter MeasureTheory Real Set Erdos5
open scoped Topology

/-- The nine-point theorem of Banks, Freiberg and Maynard (BFM16, Theorem 1.1), only for
rational shifts, in the original prime normalization `(p_{n+1} - p_n) / log p_n`. -/
def H1 : Prop := ∀ q : Fin 9 → ℚ, (∀ i, 0 ≤ q i) → StrictMono q →
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => ((Nat.nth Nat.Prime (n k + 1) - Nat.nth Nat.Prime (n k) : ℕ) : ℝ) /
        log (Nat.nth Nat.Prime (n k))) atTop (𝓝 ((q j : ℝ) - q i))

/-- Passing from prime normalization to index normalization: `log p_n / log n → 1`. -/
def H2 : Prop := Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)

/-- One greedy step: pick a point near the bottom of `A`, discard a short
initial segment and one translate of `D`. -/
lemma greedy_step {ε T : ℝ} {D A : Set ℝ} (he : 0 < ε) (hD : volume D ≠ ⊤)
    (hA : A ⊆ Icc 0 T) (hpos : 0 < volume.real A) :
    ∃ x ∈ A, ∃ B ⊆ A, (∀ y ∈ B, x < y ∧ y - x ∉ D) ∧
      volume.real A - ε - volume.real D ≤ volume.real B := by
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  have hbdd : BddBelow A := ⟨0, fun y hy => (hA hy).1⟩
  set m := sInf A
  obtain ⟨x, hxA, hxm⟩ := exists_lt_of_csInf_lt hne (show m < m + ε by linarith)
  have hmx : m ≤ x := csInf_le hbdd hxA
  let J := Icc m x
  let E := (fun y : ℝ => y - x) ⁻¹' D
  have hE : volume E = volume D := by
    simp only [E, sub_eq_add_neg]
    exact measure_preimage_add_right _ _ _
  have hJ : volume J ≠ ⊤ := by simp [J, Real.volume_Icc]
  have hJr : volume.real J ≤ ε := by
    simp only [J]; rw [Real.volume_real_Icc_of_le hmx]; linarith
  refine ⟨x, hxA, (A \ J) \ E, fun y hy => hy.1.1, ?_, ?_⟩
  · rintro y ⟨⟨hyA, hyJ⟩, hyE⟩
    have hxy : x < y := by
      by_contra hc
      exact hyJ ⟨csInf_le hbdd hyA, not_lt.mp hc⟩
    exact ⟨hxy, hyE⟩
  · have hE' : volume E ≠ ⊤ := hE ▸ hD
    have h1 := le_measureReal_sdiff (s₁ := A) hJ
    have h2 := le_measureReal_sdiff (s₁ := A \ J) hE'
    have h3 : volume.real E = volume.real D := congrArg ENNReal.toReal hE
    linarith

/-- Iterating the greedy step yields `n+1` increasing points of `A` whose
pairwise differences avoid `D`. -/
lemma greedy_points {ε T : ℝ} {D : Set ℝ} (he : 0 < ε) (hD : volume D ≠ ⊤) :
    ∀ (n : ℕ) (A : Set ℝ), A ⊆ Icc 0 T →
      n * (ε + volume.real D) < volume.real A →
      ∃ β : Fin (n + 1) → ℝ, (∀ i, β i ∈ A) ∧ StrictMono β ∧
        ∀ i j, i < j → β j - β i ∉ D := by
  intro n
  induction n with
  | zero =>
    intro A _ hp
    have hne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hp
    obtain ⟨x, hx⟩ := hne
    refine ⟨fun _ => x, fun _ => hx, fun i j h => ?_, fun i j h => ?_⟩
    · exact absurd h (by omega)
    · exact absurd h (by omega)
  | succ n ih =>
    intro A hA hp
    have hDn := measureReal_nonneg (μ := volume) (s := D)
    have hpos : 0 < volume.real A := by
      have : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (ε + volume.real D) := by positivity
      linarith
    obtain ⟨x, hx, B, hBA, hB, hvol⟩ := greedy_step he hD hA hpos
    obtain ⟨β, hβB, hβmono, hβD⟩ := ih B (hBA.trans hA) (by push_cast at hp; nlinarith)
    have key : ∀ k, x < β k ∧ β k - x ∉ D := fun k => hB _ (hβB k)
    refine ⟨Fin.cons x β, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun t => ?_) i
      · simpa using hx
      · simpa using hBA (hβB t)
    · intro i j hij
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ b =>
        induction i using Fin.cases with
        | zero => simpa using (key b).1
        | succ a => simpa using hβmono (Fin.succ_lt_succ_iff.mp hij)
    · intro i j hij
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ b =>
        induction i using Fin.cases with
        | zero => simpa using (key b).2
        | succ a => simpa using hβD a b (Fin.succ_lt_succ_iff.mp hij)

/-- Rational nine-point theorem in the index normalization. -/
lemma rat_nine_point (h1 : H1) (h2 : H2) (q : Fin 9 → ℚ) (hq : ∀ i, 0 ≤ q i)
    (hmono : StrictMono q) : ∃ i j, i < j ∧ (q j : ℝ) - q i ∈ limitPointSet := by
  obtain ⟨i, j, hij, n, hn, hlim⟩ := h1 q hq hmono
  refine ⟨i, j, hij, (mem_limitPointSet_iff _).2 ⟨n, hn, ?_⟩⟩
  have h := hlim.mul (h2.comp hn.tendsto_atTop)
  rw [mul_one] at h
  apply h.congr
  intro k
  have hp : 0 < log (Nat.nth Nat.Prime (n k)) :=
    Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime (n k)).one_lt)
  simp [normalizedGap, primeGap, div_mul_div_cancel₀, hp.ne']

/-- Real nine-point theorem: perturb to rational shifts using that the limit point set
is closed. -/
lemma nine_point (h1 : H1) (h2 : H2) (β : Fin 9 → ℝ) (hβ : ∀ i, 0 ≤ β i)
    (hmono : StrictMono β) : ∃ i j, i < j ∧ β j - β i ∈ limitPointSet := by
  by_contra hcon
  push Not at hcon
  set β' : Fin 9 → ℝ := fun i => β i + 1 with hβ'
  have hU : ∀ᶠ γ in 𝓝 β', (∀ i, 0 < γ i) ∧
      ∀ i, ∀ j, i < j → γ i < γ j ∧ γ j - γ i ∉ limitPointSet := by
    refine (Filter.eventually_all.2 fun i => ?_).and
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)
    · exact ((continuous_apply i).tendsto β').eventually
        (lt_mem_nhds (by simp only [hβ']; linarith [hβ i]))
    · by_cases hij : i < j
      · have hopen : IsOpen ({x : ℝ | 0 < x} ∩ limitPointSetᶜ) :=
          (isOpen_lt continuous_const continuous_id).inter isClosed_limitPointSet.isOpen_compl
        have hmem : β' j - β' i ∈ {x : ℝ | 0 < x} ∩ limitPointSetᶜ := by
          refine ⟨?_, ?_⟩
          · show 0 < β' j - β' i
            simp only [hβ']; linarith [hmono hij]
          · show β' j - β' i ∉ limitPointSet
            have : β' j - β' i = β j - β i := by simp only [hβ']; ring
            rw [this]; exact hcon i j hij
        filter_upwards [(((continuous_apply j).sub (continuous_apply i)).tendsto β').eventually
          (hopen.mem_nhds hmem)] with γ hγ
        intro _
        exact ⟨by linarith [show (0:ℝ) < γ j - γ i from hγ.1], hγ.2⟩
      · exact Filter.Eventually.of_forall fun γ h => absurd h hij
  have hdense := DenseRange.piMap (fun _ : Fin 9 => Rat.denseRange_cast (𝕜 := ℝ))
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hdense.inter_nhds_nonempty hU
  obtain ⟨hpos, hpair⟩ := hq
  have hc : ∀ k, Pi.map (fun _ : Fin 9 => ((↑) : ℚ → ℝ)) q k = (q k : ℝ) := fun _ => rfl
  simp only [hc] at hpos hpair
  obtain ⟨i, j, hij, hmem⟩ := rat_nine_point h1 h2 q
    (fun i => by exact_mod_cast (hpos i).le)
    (fun i j h => by exact_mod_cast (hpair i j h).1)
  exact (hpair i j hij).2 hmem

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.banks_freiberg_maynard_measure := by
  intro h1 h2
  intro δ hδ
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  set D := limitPointSet ∩ Icc 0 T with hDdef
  have hD : volume D ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (by simp [Real.volume_Icc])
  rw [ENNReal.ofReal_le_iff_le_toReal hD]
  change (1 - δ) * T / 8 ≤ volume.real D
  have hDn := measureReal_nonneg (μ := volume) (s := D)
  suffices h8 : T / 8 ≤ volume.real D by nlinarith
  by_contra hlt0
  have hlt := not_le.mp hlt0
  set ε := (T - 8 * volume.real D) / 16 with hεdef
  have he : 0 < ε := by rw [hεdef]; linarith
  have hvol : volume.real (Icc 0 T) = T := by
    rw [Real.volume_real_Icc_of_le hT.le, sub_zero]
  obtain ⟨β, hβA, hβmono, hβD⟩ := greedy_points he hD 8 (Icc 0 T) subset_rfl (by
    rw [hvol]; push_cast; rw [hεdef]; linarith)
  obtain ⟨i, j, hij, hmem⟩ := nine_point h1 h2 β (fun k => (hβA k).1) hβmono
  apply hβD i j hij
  refine ⟨hmem, ?_, ?_⟩
  · linarith [hβmono hij]
  · linarith [(hβA j).2, (hβA i).1]

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R2
