import OMAStatements.S_wp_caratheodory_conjecture
-- Problem: Carathéodory conjecture
-- Upstream: formal-conjectures statements/wp-caratheodory-conjecture.lean:0 (declaration OMA.S_wp_caratheodory_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- PARTIAL (fable relay leg 2, 29 Nov 2026). The three lemmas below are basic chart API only.
-- They move no difficulty: the main theorem is the full C^2 Caratheodory conjecture and is open.

namespace OMA.CaratheodoryAux

open OMA.S_wp_caratheodory_conjecture

/-- The chart sends the origin to the base point. -/
theorem chartPoint_zero (p : EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (h0 : h 0 = 0) :
    chartPoint p Φ h 0 = p := by
  simp [chartPoint, h0]

/-- The base point of a graph chart lies on the surface. -/
theorem graphChart_mem {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hc : GraphChart S p Φ h) : p ∈ S := by
  obtain ⟨-, h0, -, U, V, -, hU0, -, -, hSV⟩ := hc
  have hp : chartPoint p Φ h 0 ∈ chartPoint p Φ h '' U := Set.mem_image_of_mem _ hU0
  rw [← hSV, chartPoint_zero p Φ h h0] at hp
  exact hp.1

/-- An umbilic point lies on the surface. -/
theorem isUmbilic_mem {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}
    (hu : IsUmbilic S p) : p ∈ S := by
  obtain ⟨Φ, h, hc, -⟩ := hu
  exact graphChart_mem hc

/-! ### Pillar 1: Linear algebra helpers, chart injectivity, and translation invariance -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Standard basis vectors of `E3`. -/
noncomputable def e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Standard basis vectors of `E2`. -/
noncomputable def e2 (i : Fin 2) : E2 := EuclideanSpace.single i 1

/-- Isometric embedding of `E2` into the first two coordinates of `E3`. -/
noncomputable def embed2 : E2 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e3 0) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (e3 1)

/-- Orthogonal projection of `E3` onto its first two coordinates in `E2`. -/
noncomputable def proj2 : E3 →L[ℝ] E2 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (e2 0) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (e2 1)

lemma e3_apply (i j : Fin 3) : e3 i j = if j = i then 1 else 0 := by
  simp [e3]

lemma e2_apply (i j : Fin 2) : e2 i j = if j = i then 1 else 0 := by
  simp [e2]

@[simp] lemma embed2_apply_zero (x : E2) : embed2 x 0 = x 0 := by
  simp [embed2, e3_apply]

@[simp] lemma embed2_apply_one (x : E2) : embed2 x 1 = x 1 := by
  simp [embed2, e3_apply]

@[simp] lemma embed2_apply_two (x : E2) : embed2 x 2 = 0 := by
  simp [embed2, e3_apply]

@[simp] lemma proj2_apply_zero (v : E3) : proj2 v 0 = v 0 := by
  simp [proj2, e2_apply]

@[simp] lemma proj2_apply_one (v : E3) : proj2 v 1 = v 1 := by
  simp [proj2, e2_apply]

@[simp] lemma proj2_embed2 (x : E2) : proj2 (embed2 x) = x := by
  ext i
  fin_cases i <;> simp

@[simp] lemma proj2_e3_two : proj2 (e3 2) = 0 := by
  ext i
  fin_cases i <;> simp [e3_apply]

lemma eq_embed2_add_e3_two (v : E3) : v = embed2 (proj2 v) + v 2 • e3 2 := by
  ext i
  fin_cases i <;> simp [e3_apply]

lemma inner_e3 (v : E3) (i : Fin 3) : inner ℝ v (e3 i) = v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> simp [e3_apply]

lemma inner_e3_left (i : Fin 3) (v : E3) : inner ℝ (e3 i) v = v i := by
  rw [real_inner_comm, inner_e3]

lemma inner_embed2 (x y : E2) : inner ℝ (embed2 x) (embed2 y) = inner ℝ x y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_two, star_trivial,
    embed2_apply_zero, embed2_apply_one, embed2_apply_two, mul_zero, add_zero]

lemma norm_embed2 (x : E2) : ‖embed2 x‖ = ‖x‖ := by
  have h1 : ‖embed2 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_embed2]
  nlinarith [norm_nonneg (embed2 x), norm_nonneg x]

lemma inner_embed2_e3_two (x : E2) : inner ℝ (embed2 x) (e3 2) = 0 := by
  rw [inner_e3, embed2_apply_two]

lemma norm_e3 (i : Fin 3) : ‖e3 i‖ = 1 := by
  simp [e3]

lemma chartPoint_eq_embed2 (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    chartPoint p Φ h x = p + Φ (embed2 x + h x • e3 2) := by
  simp [chartPoint, embed2, e3]

lemma proj2_symm_chartPoint (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    proj2 (Φ.symm (chartPoint p Φ h x - p)) = x := by
  rw [chartPoint_eq_embed2, add_sub_cancel_left, Φ.symm_apply_apply, map_add, map_smul,
    proj2_embed2, proj2_e3_two, smul_zero, add_zero]

lemma coord2_symm_chartPoint (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    (Φ.symm (chartPoint p Φ h x - p)) 2 = h x := by
  rw [chartPoint_eq_embed2, add_sub_cancel_left, Φ.symm_apply_apply]
  simp [e3_apply]

theorem chartPoint_injective (p : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) :
    Function.Injective (chartPoint p Φ h) := by
  intro x y hxy
  have h1 := congrArg (fun q => proj2 (Φ.symm (q - p))) hxy
  simpa only [proj2_symm_chartPoint] using h1

theorem chartPoint_translate (p a : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    chartPoint (p - a) Φ h x + a = chartPoint p Φ h x := by
  simp only [chartPoint]
  abel

theorem graphChart_translate (S : Set E3) (p a : E3) (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) :
    GraphChart ((· + a) ⁻¹' S) (p - a) Φ h ↔ GraphChart S p Φ h := by
  constructor
  · rintro ⟨hc, h0, hdf, U, V, hUo, hU0, hVo, hpV, hSV⟩
    refine ⟨hc, h0, hdf, U, (· - a) ⁻¹' V, hUo, hU0,
      hVo.preimage (continuous_id.sub continuous_const), by simpa using hpV, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hqS, hqV⟩
      have hmem : q - a ∈ ((· + a) ⁻¹' S) ∩ V := ⟨by simpa using hqS, hqV⟩
      rw [hSV] at hmem
      obtain ⟨x, hxU, hxeq⟩ := hmem
      refine ⟨x, hxU, ?_⟩
      rw [← chartPoint_translate p a Φ h x, hxeq, sub_add_cancel]
    · rintro ⟨x, hxU, rfl⟩
      have hmem : chartPoint (p - a) Φ h x ∈ chartPoint (p - a) Φ h '' U :=
        Set.mem_image_of_mem _ hxU
      rw [← hSV] at hmem
      refine ⟨?_, ?_⟩
      · simpa [chartPoint_translate] using hmem.1
      · have heq : chartPoint p Φ h x - a = chartPoint (p - a) Φ h x := by
          rw [← chartPoint_translate p a Φ h x, add_sub_cancel_right]
        simpa [heq] using hmem.2
  · rintro ⟨hc, h0, hdf, U, V, hUo, hU0, hVo, hpV, hSV⟩
    refine ⟨hc, h0, hdf, U, (· + a) ⁻¹' V, hUo, hU0,
      hVo.preimage (continuous_id.add continuous_const), by simpa using hpV, ?_⟩
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hqS, hqV⟩
      have hmem : q + a ∈ S ∩ V := ⟨hqS, hqV⟩
      rw [hSV] at hmem
      obtain ⟨x, hxU, hxeq⟩ := hmem
      refine ⟨x, hxU, ?_⟩
      have : chartPoint (p - a) Φ h x + a = q + a := by rw [chartPoint_translate, hxeq]
      exact add_right_cancel this
    · rintro ⟨x, hxU, rfl⟩
      have hmem : chartPoint p Φ h x ∈ chartPoint p Φ h '' U := Set.mem_image_of_mem _ hxU
      rw [← hSV] at hmem
      simpa [chartPoint_translate] using hmem

theorem isUmbilic_translate (S : Set E3) (p a : E3) :
    IsUmbilic ((· + a) ⁻¹' S) (p - a) ↔ IsUmbilic S p := by
  constructor
  · rintro ⟨Φ, h, hc, c, hH⟩
    exact ⟨Φ, h, (graphChart_translate S p a Φ h).mp hc, c, hH⟩
  · rintro ⟨Φ, h, hc, c, hH⟩
    exact ⟨Φ, h, (graphChart_translate S p a Φ h).mpr hc, c, hH⟩

/-! ### Pillar 2: Convex body topology and radial homeomorphism to the unit sphere -/

/-- A convex combination of an interior point and a point of a convex set lies in the interior. -/
theorem convex_combo_mem_interior {K : Set E3} (hK : Convex ℝ K)
    {x y : E3} (hx : x ∈ interior K) (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • x + t • y ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx ⊢
  obtain ⟨δ, hδ, hball⟩ := hx
  refine ⟨(1 - t) * δ, mul_pos (sub_pos.mpr ht1) hδ, ?_⟩
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  set w : E3 := (1 - t)⁻¹ • (z - t • y)
  have hw : w ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w - x = (1 - t)⁻¹ • (z - ((1 - t) • x + t • y)) := by
      simp only [w, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    rw [inv_mul_lt_iff₀ h1t]
    simpa [mul_comm] using hz
  have hz_eq : z = (1 - t) • w + t • y := by
    simp only [w, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, sub_add_cancel]
  rw [hz_eq]
  exact hK (hball hw) hy h1t.le ht0 (sub_add_cancel 1 t)

/-- Every point of a convex set with nonempty interior lies in the closure of its interior. -/
theorem convex_subset_closure_interior {K : Set E3} (hK : Convex ℝ K)
    {x₀ : E3} (hx₀ : x₀ ∈ interior K) : K ⊆ closure (interior K) := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hxy : y = x₀
  · exact ⟨x₀, hx₀, by simpa [hxy] using hε⟩
  · have hpos : 0 < dist y x₀ := dist_pos.mpr hxy
    set s : ℝ := min (1 / 2) (ε / (2 * dist y x₀))
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos hε (mul_pos two_pos hpos))
    have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨s • x₀ + (1 - s) • y, ?_, ?_⟩
    · have h := convex_combo_mem_interior hK hx₀ hy (sub_nonneg.mpr hs1.le) (by linarith)
      simpa [sub_sub_cancel] using h
    · have hdiff : y - (s • x₀ + (1 - s) • y) = s • (y - x₀) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm]
      have hsle : s ≤ ε / (2 * dist y x₀) := min_le_right _ _
      have hmul : s * dist y x₀ ≤ ε / 2 := by
        calc s * dist y x₀ ≤ (ε / (2 * dist y x₀)) * dist y x₀ :=
              mul_le_mul_of_nonneg_right hsle hpos.le
          _ = ε / 2 := by field_simp
      linarith

/-- Radial scaling factor along ray `u`: `sup {t | t • u ∈ K}`. -/
noncomputable def radialScale (K : Set E3) (u : E3) : ℝ :=
  sSup {t : ℝ | t • u ∈ K}

lemma radialScale_bddAbove {K : Set E3} (hK_comp : IsCompact K) {u : E3} (hu : u ≠ 0) :
    BddAbove {t : ℝ | t • u ∈ K} := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E3)
  refine ⟨max R 0 / ‖u‖, ?_⟩
  intro t ht
  have hnorm : ‖t • u‖ ≤ R := by
    have := hR ht
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  rw [norm_smul, Real.norm_eq_abs] at hnorm
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [le_div_iff₀ hu_pos]
  calc t * ‖u‖ ≤ |t| * ‖u‖ := mul_le_mul_of_nonneg_right (le_abs_self t) hu_pos.le
    _ ≤ R := hnorm
    _ ≤ max R 0 := le_max_left _ _

lemma radialScale_pos {K : Set E3} (hK_comp : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    {u : E3} (hu : u ≠ 0) : 0 < radialScale K u := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨δ, hδ, hball⟩ := h0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have ht_pos : 0 < δ / (2 * ‖u‖) := div_pos hδ (mul_pos two_pos hu_pos)
  have ht_mem : (δ / (2 * ‖u‖)) ∈ {t : ℝ | t • u ∈ K} := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp
    rw [this]
    linarith
  exact lt_of_lt_of_le ht_pos (le_csSup (radialScale_bddAbove hK_comp hu) ht_mem)

lemma radialScale_smul_mem {K : Set E3} (hK_comp : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    {u : E3} (hu : u ≠ 0) : radialScale K u • u ∈ K := by
  have hne : {t : ℝ | t • u ∈ K}.Nonempty := ⟨0, by simpa using interior_subset h0⟩
  have hclosed : IsClosed {t : ℝ | t • u ∈ K} :=
    hK_comp.isClosed.preimage (continuous_id.smul continuous_const)
  exact hclosed.csSup_mem hne (radialScale_bddAbove hK_comp hu)

lemma radialScale_smul_mem_frontier {K : Set E3} (hK_comp : IsCompact K)
    (h0 : (0 : E3) ∈ interior K) {u : E3} (hu : u ≠ 0) :
    radialScale K u • u ∈ frontier K := by
  rw [frontier, hK_comp.isClosed.closure_eq]
  refine ⟨radialScale_smul_mem hK_comp h0 hu, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨δ, hδ, hball⟩ := hint
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ε : ℝ := δ / (2 * ‖u‖)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos hu_pos)
  have hmem : (radialScale K u + ε) • u ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖u‖ = δ / 2 := by simp [ε]; field_simp
    rw [this]
    linarith
  have hle : radialScale K u + ε ≤ radialScale K u :=
    le_csSup (radialScale_bddAbove hK_comp hu) hmem
  linarith

lemma frontier_ne_zero {K : Set E3} (h0 : (0 : E3) ∈ interior K) {p : E3}
    (hp : p ∈ frontier K) : p ≠ 0 := by
  rintro rfl
  exact hp.2 h0

lemma radialScale_of_frontier {K : Set E3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : E3) ∈ interior K) {p : E3} (hp : p ∈ frontier K) :
    radialScale K p = 1 := by
  have hp_ne : p ≠ 0 := frontier_ne_zero h0 hp
  have hpK : p ∈ K := by
    have := hp.1
    rwa [hK_comp.isClosed.closure_eq] at this
  have hge : 1 ≤ radialScale K p :=
    le_csSup (radialScale_bddAbove hK_comp hp_ne) (by simpa using hpK)
  by_contra hne
  have hgt : 1 < radialScale K p := lt_of_le_of_ne hge (Ne.symm hne)
  have hpos : 0 < radialScale K p := by linarith
  have hmem : radialScale K p • p ∈ K := radialScale_smul_mem hK_comp h0 hp_ne
  set t : ℝ := (radialScale K p)⁻¹
  have ht0 : 0 ≤ t := inv_nonneg.mpr hpos.le
  have ht1 : t < 1 := (inv_lt_one_iff₀).mpr (Or.inr hgt)
  have hint := convex_combo_mem_interior hK_conv h0 hmem ht0 ht1
  have heq : (1 - t) • (0 : E3) + t • (radialScale K p • p) = p := by
    simp [t, smul_smul, inv_mul_cancel₀ hpos.ne']
  rw [heq] at hint
  exact hp.2 hint

lemma radialScale_smul_pos {K : Set E3} (hK_comp : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    {u : E3} (hu : u ≠ 0) {c : ℝ} (hc : 0 < c) :
    radialScale K (c • u) = c⁻¹ * radialScale K u := by
  have hcu : c • u ≠ 0 := smul_ne_zero hc.ne' hu
  have hne_u : {s : ℝ | s • u ∈ K}.Nonempty := ⟨0, by simpa using interior_subset h0⟩
  have hne_cu : {t : ℝ | t • (c • u) ∈ K}.Nonempty := ⟨0, by simpa using interior_subset h0⟩
  have hbdd_u := radialScale_bddAbove hK_comp hu
  have hbdd_cu := radialScale_bddAbove hK_comp hcu
  unfold radialScale
  apply le_antisymm
  · apply csSup_le hne_cu
    intro t ht
    have hmem : (t * c) • u ∈ K := by rwa [mul_smul]
    have hle : t * c ≤ sSup {s : ℝ | s • u ∈ K} := le_csSup hbdd_u hmem
    calc t = c⁻¹ * (t * c) := by field_simp
      _ ≤ c⁻¹ * sSup {s : ℝ | s • u ∈ K} :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  · rw [← le_div_iff₀' (inv_pos.mpr hc)]
    apply csSup_le hne_u
    intro s hs
    have hmem : (c⁻¹ * s) • (c • u) ∈ K := by
      have : (c⁻¹ * s) • (c • u) = s • u := by rw [smul_smul]; congr 1; field_simp
      rwa [this]
    have hle : c⁻¹ * s ≤ sSup {t : ℝ | t • (c • u) ∈ K} := le_csSup hbdd_cu hmem
    calc s = c * (c⁻¹ * s) := by field_simp
      _ ≤ c * sSup {t : ℝ | t • (c • u) ∈ K} :=
        mul_le_mul_of_nonneg_left hle hc.le
      _ = sSup {t : ℝ | t • (c • u) ∈ K} / c⁻¹ := by field_simp

/-- Radial projection from `frontier K` to the unit sphere `S²` is a homeomorphism. -/
noncomputable def radialHomeo {K : Set E3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : E3) ∈ interior K) :
    (frontier K) ≃ₜ Metric.sphere (0 : E3) 1 := by
  haveI : CompactSpace (frontier K) :=
    isCompact_iff_compactSpace.mp (hK_comp.of_isClosed_subset isClosed_frontier
      (by rw [frontier, hK_comp.isClosed.closure_eq]; exact Set.sdiff_subset))
  let toFun : frontier K → Metric.sphere (0 : E3) 1 := fun p =>
    ⟨‖p.1‖⁻¹ • p.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀
        (norm_ne_zero_iff.mpr (frontier_ne_zero h0 p.2))]⟩
  let invFun : Metric.sphere (0 : E3) 1 → frontier K := fun u =>
    ⟨radialScale K u.1 • u.1,
      radialScale_smul_mem_frontier hK_comp h0 (by
        intro hu
        have := u.2
        simp [hu] at this)⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    ext1
    dsimp [toFun, invFun]
    have hp_ne : p.1 ≠ 0 := frontier_ne_zero h0 p.2
    have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp_ne
    rw [radialScale_smul_pos hK_comp h0 hp_ne (inv_pos.mpr hp_pos), inv_inv,
      radialScale_of_frontier hK_comp hK_conv h0 p.2, mul_one, smul_smul,
      mul_inv_cancel₀ hp_pos.ne', one_smul]
  have hright : Function.RightInverse invFun toFun := by
    intro u
    ext1
    dsimp [toFun, invFun]
    have hu_norm : ‖u.1‖ = 1 := by simp
    have hu_ne : u.1 ≠ 0 := by intro h; simp [h] at hu_norm
    have hr_pos : 0 < radialScale K u.1 := radialScale_pos hK_comp h0 hu_ne
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hr_pos.ne', one_smul]
  have hcont : Continuous toFun := by
    apply Continuous.subtype_mk
    have hval : Continuous (fun p : frontier K => (p : E3)) := continuous_subtype_val
    have hinv : Continuous (fun p : frontier K => ‖(p : E3)‖⁻¹) :=
      (continuous_norm.comp hval).inv₀ (fun p => norm_ne_zero_iff.mpr (frontier_ne_zero h0 p.2))
    exact hinv.smul hval
  exact hcont.homeoOfEquivCompactToT2 (f := ⟨toFun, invFun, hleft, hright⟩)

lemma radialHomeo_apply {K : Set E3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : E3) ∈ interior K) (p : frontier K) :
    (radialHomeo hK_comp hK_conv h0 p : E3) = ‖p.1‖⁻¹ • p.1 := rfl

lemma radialHomeo_symm_apply {K : Set E3} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (h0 : (0 : E3) ∈ interior K) (u : Metric.sphere (0 : E3) 1) :
    ((radialHomeo hK_comp hK_conv h0).symm u : E3) = radialScale K u.1 • u.1 := rfl

/-! ### Pillar 3: GraphChart differential geometry and chart independence of IsUmbilic -/

/-- Reflection in the third coordinate of `E3`. -/
noncomputable def reflectZ : E3 ≃ₗᵢ[ℝ] E3 :=
  { toFun := fun v => embed2 (proj2 v) - v 2 • e3 2
    invFun := fun v => embed2 (proj2 v) - v 2 • e3 2
    map_add' := fun u v => by
      simp only [map_add, PiLp.add_apply, add_smul]
      abel
    map_smul' := fun c v => by
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_sub]
    left_inv := fun v => by
      ext i
      fin_cases i <;> simp [e3_apply]
    right_inv := fun v => by
      ext i
      fin_cases i <;> simp [e3_apply]
    norm_map' := fun v => by
      change ‖embed2 (proj2 v) - v 2 • e3 2‖ = ‖v‖
      have hsq : ‖embed2 (proj2 v) - v 2 • e3 2‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [e3_apply]
      nlinarith [norm_nonneg (embed2 (proj2 v) - v 2 • e3 2), norm_nonneg v] }

@[simp] lemma reflectZ_embed2 (x : E2) : reflectZ (embed2 x) = embed2 x := by
  ext i
  fin_cases i <;> simp [reflectZ]

@[simp] lemma reflectZ_e3_two : reflectZ (e3 2) = -e3 2 := by
  ext i
  fin_cases i <;> simp [reflectZ, e3_apply]

/-- Negating the normal direction and height function preserves `GraphChart`. -/
theorem graphChart_flip {S : Set E3} {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart S p Φ h) :
    GraphChart S p (reflectZ.trans Φ) (fun x => -h x) := by
  obtain ⟨hdiff, h0, hdf, U, V, hUo, hU0, hVo, hpV, hSV⟩ := hc
  refine ⟨hdiff.neg, by simp [h0], ?_, U, V, hUo, hU0, hVo, hpV, ?_⟩
  · have hfd : HasFDerivAt (fun x => -h x) (-(fderiv ℝ h 0)) 0 :=
      (hdiff.differentiable (by decide) 0).hasFDerivAt.neg
    rw [hfd.fderiv, hdf, neg_zero]
  · rw [hSV]
    congr 1
    funext x
    simp [chartPoint_eq_embed2, reflectZ_embed2, reflectZ_e3_two]

/-- Derivative of `chartPoint p Φ h` at any point `x`. -/
lemma hasFDerivAt_chartPoint {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ} {x : E2}
    (hd : DifferentiableAt ℝ h x) :
    HasFDerivAt (chartPoint p Φ h)
      (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h x).smulRight (e3 2))) x := by
  have h1 : HasFDerivAt (fun y => embed2 y + h y • e3 2)
      (embed2 + (fderiv ℝ h x).smulRight (e3 2)) x :=
    embed2.hasFDerivAt.add (hd.hasFDerivAt.smul_const (e3 2))
  have h2 : HasFDerivAt (fun y => Φ (embed2 y + h y • e3 2))
      (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h x).smulRight (e3 2))) x :=
    Φ.toContinuousLinearMap.hasFDerivAt.comp x h1
  have h3 := (hasFDerivAt_const p x).add h2
  simp only [zero_add] at h3
  have heq : chartPoint p Φ h = (fun _ => p) + (fun y => Φ (embed2 y + h y • e3 2)) := by
    funext y
    exact chartPoint_eq_embed2 p Φ h y
  rw [heq]
  exact h3

lemma continuous_chartPoint {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ} (hh : Continuous h) :
    Continuous (chartPoint p Φ h) := by
  have heq : chartPoint p Φ h = fun x => p + Φ (embed2 x + h x • e3 2) := by
    funext x; exact chartPoint_eq_embed2 p Φ h x
  rw [heq]
  exact continuous_const.add (Φ.continuous.comp (embed2.continuous.add (hh.smul continuous_const)))

/-- Two `GraphChart`s at the same point have the same normal line. -/
theorem graphChart_normal_unique {S : Set E3} {p : E3}
    {Φ₁ Φ₂ : E3 ≃ₗᵢ[ℝ] E3} {h₁ h₂ : E2 → ℝ}
    (hc₁ : GraphChart S p Φ₁ h₁) (hc₂ : GraphChart S p Φ₂ h₂) :
    Φ₂ (e3 2) = Φ₁ (e3 2) ∨ Φ₂ (e3 2) = -Φ₁ (e3 2) := by
  obtain ⟨hd₁, h₁0, hdf₁, U₁, V₁, hU₁o, hU₁0, hV₁o, hpV₁, hSV₁⟩ := hc₁
  obtain ⟨hd₂, h₂0, hdf₂, U₂, V₂, hU₂o, hU₂0, hV₂o, hpV₂, hSV₂⟩ := hc₂
  have hcont₁ : Continuous (chartPoint p Φ₁ h₁) :=
    continuous_chartPoint (hd₁.continuous)
  have horth : ∀ v : E2, inner ℝ (Φ₂ (e3 2)) (Φ₁ (embed2 v)) = 0 := by
    intro v
    let γ : ℝ → E3 := fun t => chartPoint p Φ₁ h₁ (t • v)
    let w : ℝ → E2 := fun t => proj2 (Φ₂.symm (γ t - p))
    have hγ0 : γ 0 = p := by simp [γ, chartPoint_zero p Φ₁ h₁ h₁0]
    have hw0 : w 0 = 0 := by simp [w, hγ0]
    have hγ_cont : Continuous γ := hcont₁.comp (continuous_id.smul continuous_const)
    have hmem : ∀ᶠ t : ℝ in nhds 0, γ t ∈ S ∩ V₂ := by
      have h1 : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • v ∈ U₁ := by
        have hcont_sv : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
        exact hcont_sv.continuousAt.preimage_mem_nhds (by simpa using hU₁o.mem_nhds hU₁0)
      have h2 : ∀ᶠ t : ℝ in nhds (0 : ℝ), γ t ∈ V₂ :=
        hγ_cont.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hV₂o.mem_nhds hpV₂)
      filter_upwards [h1, h2] with t ht1 ht2
      have hS : γ t ∈ S := by
        have hmem1 : γ t ∈ chartPoint p Φ₁ h₁ '' U₁ := Set.mem_image_of_mem _ ht1
        rw [← hSV₁] at hmem1
        exact hmem1.1
      exact ⟨hS, ht2⟩
    have heq : (fun t => (Φ₂.symm (γ t - p)) 2) =ᶠ[nhds 0] (fun t => h₂ (w t)) := by
      filter_upwards [hmem] with t ht
      rw [hSV₂] at ht
      obtain ⟨y, _, hy⟩ := ht
      have hwy : w t = y := by
        simp only [w, ← hy, proj2_symm_chartPoint]
      rw [hwy, ← hy, coord2_symm_chartPoint]
    have hγ_deriv : HasDerivAt γ (Φ₁ (embed2 v)) 0 := by
      have hfd1 : HasFDerivAt (chartPoint p Φ₁ h₁)
          (Φ₁.toContinuousLinearMap.comp embed2) ((0 : ℝ) • v) := by
        rw [zero_smul]
        have h := hasFDerivAt_chartPoint (p := p) (Φ := Φ₁)
          (hd₁.differentiable (by decide) 0)
        rwa [hdf₁, ContinuousLinearMap.zero_smulRight, add_zero] at h
      have hline : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact hfd1.comp_hasDerivAt (0 : ℝ) hline
    have hlhs : HasDerivAt (fun t => (Φ₂.symm (γ t - p)) 2)
        (inner ℝ (Φ₂ (e3 2)) (Φ₁ (embed2 v))) (0 : ℝ) := by
      have hsub : HasDerivAt (fun t => γ t - p) (Φ₁ (embed2 v)) (0 : ℝ) :=
        hγ_deriv.sub_const p
      have hlin : HasDerivAt (fun t => (EuclideanSpace.proj (2 : Fin 3)) (Φ₂.symm (γ t - p)))
          ((EuclideanSpace.proj (2 : Fin 3)) (Φ₂.symm (Φ₁ (embed2 v)))) (0 : ℝ) :=
        ((EuclideanSpace.proj (2 : Fin 3)).comp Φ₂.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub
      have hval : (EuclideanSpace.proj (2 : Fin 3)) (Φ₂.symm (Φ₁ (embed2 v))) =
          inner ℝ (Φ₂ (e3 2)) (Φ₁ (embed2 v)) := by
        change (Φ₂.symm (Φ₁ (embed2 v))) 2 = _
        rw [← inner_e3_left, ← Φ₂.inner_map_map, Φ₂.apply_symm_apply]
      rw [hval] at hlin
      exact hlin
    have hrhs : HasDerivAt (fun t => h₂ (w t)) (0 : ℝ) (0 : ℝ) := by
      have hw_deriv : HasDerivAt w (proj2 (Φ₂.symm (Φ₁ (embed2 v)))) (0 : ℝ) := by
        have hsub : HasDerivAt (fun t => γ t - p) (Φ₁ (embed2 v)) (0 : ℝ) := hγ_deriv.sub_const p
        exact (proj2.comp Φ₂.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub
      have hh₂_deriv : HasFDerivAt h₂ (0 : E2 →L[ℝ] ℝ) (w 0) := by
        rw [hw0, ← hdf₂]
        exact (hd₂.differentiable (by decide) 0).hasFDerivAt
      exact hh₂_deriv.comp_hasDerivAt (0 : ℝ) hw_deriv
    have hrhs' : HasDerivAt (fun t => (Φ₂.symm (γ t - p)) 2) 0 0 :=
      hrhs.congr_of_eventuallyEq heq
    exact hlhs.unique hrhs'
  set u : E3 := Φ₁.symm (Φ₂ (e3 2))
  have hu0 : u 0 = 0 := by
    have h := horth (e2 0)
    rw [← Φ₁.symm.inner_map_map, Φ₁.symm_apply_apply] at h
    have hemb : embed2 (e2 0) = e3 0 := by ext i; fin_cases i <;> simp [e2_apply, e3_apply]
    rw [hemb, inner_e3] at h
    exact h
  have hu1 : u 1 = 0 := by
    have h := horth (e2 1)
    rw [← Φ₁.symm.inner_map_map, Φ₁.symm_apply_apply] at h
    have hemb : embed2 (e2 1) = e3 1 := by ext i; fin_cases i <;> simp [e2_apply, e3_apply]
    rw [hemb, inner_e3] at h
    exact h
  have hunorm : ‖u‖ = 1 := by simp [u, norm_e3]
  have hu2_sq : (u 2) ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hunorm]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] at hsq
    simp only [star_trivial, hu0, hu1, mul_zero, zero_add] at hsq
    nlinarith
  have hu2 : u 2 = 1 ∨ u 2 = -1 := by
    have : (u 2 - 1) * (u 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hu2 with h | h
  · left
    have hu_eq : u = e3 2 := by ext i; fin_cases i <;> simp [hu0, hu1, h, e3_apply]
    calc Φ₂ (e3 2) = Φ₁ u := (Φ₁.apply_symm_apply _).symm
      _ = Φ₁ (e3 2) := by rw [hu_eq]
  · right
    have hu_eq : u = -e3 2 := by ext i; fin_cases i <;> simp [hu0, hu1, h, e3_apply]
    calc Φ₂ (e3 2) = Φ₁ u := (Φ₁.apply_symm_apply _).symm
      _ = -Φ₁ (e3 2) := by rw [hu_eq, map_neg]

/-- Local chart transition: two `GraphChart`s at `p` differ by an orthogonal map `A` in `O(2)`
and a sign `ε ∈ {1, -1}`. -/
theorem graphChart_transition {S : Set E3} {p : E3}
    {Φ₁ Φ₂ : E3 ≃ₗᵢ[ℝ] E3} {h₁ h₂ : E2 → ℝ}
    (hc₁ : GraphChart S p Φ₁ h₁) (hc₂ : GraphChart S p Φ₂ h₂) :
    ∃ (A : E2 ≃ₗᵢ[ℝ] E2) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      Φ₂ (e3 2) = ε • Φ₁ (e3 2) ∧
      (∀ x : E2, Φ₂.symm (Φ₁ (embed2 x)) = embed2 (A x)) ∧
      (∀ᶠ x : E2 in nhds 0, h₂ (A x) = ε * h₁ x) := by
  have hnorm := graphChart_normal_unique hc₁ hc₂
  obtain ⟨ε, hε, hΦ₂⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Φ₂ (e3 2) = ε • Φ₁ (e3 2) := by
    rcases hnorm with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hε_sq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set L : E3 ≃ₗᵢ[ℝ] E3 := Φ₁.trans Φ₂.symm
  have hLe2 : L (e3 2) = ε • e3 2 := by
    have h1 : Φ₂.symm (Φ₂ (e3 2)) = ε • Φ₂.symm (Φ₁ (e3 2)) := by
      rw [hΦ₂, map_smul]
    rw [Φ₂.symm_apply_apply] at h1
    have h2 : ε • e3 2 = Φ₂.symm (Φ₁ (e3 2)) := by
      calc ε • e3 2 = ε • (ε • Φ₂.symm (Φ₁ (e3 2))) := by rw [← h1]
        _ = (ε * ε) • Φ₂.symm (Φ₁ (e3 2)) := by rw [smul_smul]
        _ = Φ₂.symm (Φ₁ (e3 2)) := by rw [hε_sq, one_smul]
    exact h2.symm
  have hLsymm_e2 : L.symm (e3 2) = ε • e3 2 := by
    apply L.injective
    rw [L.apply_symm_apply, map_smul, hLe2, smul_smul, hε_sq, one_smul]
  have hL_coord2 : ∀ x : E2, (L (embed2 x)) 2 = 0 := by
    intro x
    rw [← inner_e3, ← L.symm.inner_map_map, L.symm_apply_apply, hLsymm_e2,
      inner_smul_right, inner_embed2_e3_two, mul_zero]
  have hLsymm_coord2 : ∀ y : E2, (L.symm (embed2 y)) 2 = 0 := by
    intro y
    rw [← inner_e3, ← L.inner_map_map, L.apply_symm_apply, hLe2,
      inner_smul_right, inner_embed2_e3_two, mul_zero]
  let A : E2 ≃ₗᵢ[ℝ] E2 :=
    { toFun := fun x => proj2 (L (embed2 x))
      invFun := fun y => proj2 (L.symm (embed2 y))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun x => by
        dsimp only
        have h1 : embed2 (proj2 (L (embed2 x))) = L (embed2 x) := by
          have := eq_embed2_add_e3_two (L (embed2 x))
          rw [hL_coord2 x, zero_smul, add_zero] at this
          exact this.symm
        rw [h1, L.symm_apply_apply, proj2_embed2]
      right_inv := fun y => by
        dsimp only
        have h1 : embed2 (proj2 (L.symm (embed2 y))) = L.symm (embed2 y) := by
          have := eq_embed2_add_e3_two (L.symm (embed2 y))
          rw [hLsymm_coord2 y, zero_smul, add_zero] at this
          exact this.symm
        rw [h1, L.apply_symm_apply, proj2_embed2]
      norm_map' := fun x => by
        change ‖proj2 (L (embed2 x))‖ = ‖x‖
        have h1 : embed2 (proj2 (L (embed2 x))) = L (embed2 x) := by
          have := eq_embed2_add_e3_two (L (embed2 x))
          rw [hL_coord2 x, zero_smul, add_zero] at this
          exact this.symm
        rw [← norm_embed2, h1, L.norm_map, norm_embed2] }
  have hA_emb : ∀ x : E2, Φ₂.symm (Φ₁ (embed2 x)) = embed2 (A x) := by
    intro x
    have := eq_embed2_add_e3_two (L (embed2 x))
    rw [hL_coord2 x, zero_smul, add_zero] at this
    exact this
  obtain ⟨hd₁, h₁0, _, U₁, V₁, hU₁o, hU₁0, _, _, hSV₁⟩ := hc₁
  obtain ⟨_, _, _, U₂, V₂, _, _, hV₂o, hpV₂, hSV₂⟩ := hc₂
  refine ⟨A, ε, hε, hΦ₂, hA_emb, ?_⟩
  have hcont₁ : Continuous (chartPoint p Φ₁ h₁) := continuous_chartPoint hd₁.continuous
  have h1 : ∀ᶠ x : E2 in nhds 0, x ∈ U₁ := hU₁o.mem_nhds hU₁0
  have h2 : ∀ᶠ x : E2 in nhds 0, chartPoint p Φ₁ h₁ x ∈ V₂ :=
    hcont₁.continuousAt.preimage_mem_nhds (by simpa [chartPoint_zero p Φ₁ h₁ h₁0] using hV₂o.mem_nhds hpV₂)
  filter_upwards [h1, h2] with x hx1 hx2
  have hmemS : chartPoint p Φ₁ h₁ x ∈ S := by
    have hm : chartPoint p Φ₁ h₁ x ∈ chartPoint p Φ₁ h₁ '' U₁ := Set.mem_image_of_mem _ hx1
    rw [← hSV₁] at hm
    exact hm.1
  have hmem2 : chartPoint p Φ₁ h₁ x ∈ S ∩ V₂ := ⟨hmemS, hx2⟩
  rw [hSV₂] at hmem2
  obtain ⟨y, _, hy⟩ := hmem2
  have hcalc : Φ₂.symm (chartPoint p Φ₁ h₁ x - p) = embed2 (A x) + (ε * h₁ x) • e3 2 := by
    rw [chartPoint_eq_embed2, add_sub_cancel_left, map_add, map_smul, map_add, map_smul,
      hA_emb x]
    change embed2 (A x) + h₁ x • L (e3 2) = _
    rw [hLe2, smul_smul, mul_comm]
  have hy_eq : y = A x := by
    have := congrArg proj2 hcalc
    rw [← hy, proj2_symm_chartPoint] at this
    simpa [map_add, map_smul, proj2_embed2, proj2_e3_two] using this
  have h2_eq : h₂ y = ε * h₁ x := by
    have := congrArg (fun v : E3 => v 2) hcalc
    rw [← hy, coord2_symm_chartPoint] at this
    simpa [e3_apply] using this
  rwa [← hy_eq]

/-- Express the second `iteratedFDeriv` via nested `fderiv`s. -/
lemma iteratedFDeriv_two_eq_fderiv {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (x u v : E2) :
    iteratedFDeriv ℝ 2 f x ![u, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x u := by
  have h1 : iteratedFDeriv ℝ 2 f x ![u, v] = fderiv ℝ (fderiv ℝ f) x u v := by
    rw [iteratedFDeriv_two_apply]
    simp
  rw [h1]
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have hev : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [hev.fderiv]
  rfl

/-- Chart independence of `IsUmbilic`: `p` is an umbilic iff its Hessian is scalar in ANY graph chart. -/
theorem isUmbilic_iff_of_graphChart {S : Set E3} {p : E3}
    {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ} (hc : GraphChart S p Φ h) :
    IsUmbilic S p ↔ ∃ c : ℝ, ∀ u v : E2, iteratedFDeriv ℝ 2 h 0 ![u, v] = c * inner ℝ u v := by
  constructor
  · rintro ⟨Φ₁, h₁, hc₁, c₁, hH₁⟩
    obtain ⟨A, ε, -, -, -, hev⟩ := graphChart_transition hc₁ hc
    have hcomp : (fun x => h (A x)) =ᶠ[nhds 0] (fun x => ε * h₁ x) := hev
    have hfd1 : ∀ᶠ x in nhds (0 : E2),
        fderiv ℝ (fun y => h (A y)) x = fderiv ℝ (fun y => ε * h₁ y) x :=
      hcomp.eventuallyEq_nhds.mono (fun _ hx => hx.fderiv_eq)
    have hfd_lhs : ∀ x v : E2, fderiv ℝ (fun y => h (A y)) x v = fderiv ℝ h (A x) (A v) := by
      intro x v
      have hdh : DifferentiableAt ℝ h (A x) := hc.1.differentiable (by decide) (A x)
      have hfd : HasFDerivAt (fun y => h (A y))
          ((fderiv ℝ h (A x)).comp A.toContinuousLinearMap) x :=
        hdh.hasFDerivAt.comp x A.toContinuousLinearMap.hasFDerivAt
      rw [hfd.fderiv]
      rfl
    have hfd_rhs : ∀ x v : E2, fderiv ℝ (fun y => ε * h₁ y) x v = ε * fderiv ℝ h₁ x v := by
      intro x v
      have hdh₁ : DifferentiableAt ℝ h₁ x := hc₁.1.differentiable (by decide) x
      have hfd := hdh₁.hasFDerivAt.const_mul ε
      rw [hfd.fderiv]
      rfl
    refine ⟨ε * c₁, ?_⟩
    intro u v
    have hev_v : (fun x => fderiv ℝ h (A x) (A (A.symm v))) =ᶠ[nhds 0]
        (fun x => ε * fderiv ℝ h₁ x (A.symm v)) := by
      filter_upwards [hfd1] with x hx
      have hxv := congrArg (fun L : E2 →L[ℝ] ℝ => L (A.symm v)) hx
      rwa [hfd_lhs, hfd_rhs] at hxv
    have hdh_fderiv : DifferentiableAt ℝ (fun y => fderiv ℝ h y v) (A 0) := by
      have hdf := (hc.1.fderiv_right (m := 1) (by decide)).differentiable (by decide) (A 0)
      exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp (A 0) hdf
    have hfd2_lhs : HasFDerivAt (fun x => fderiv ℝ h (A x) v)
        ((fderiv ℝ (fun y => fderiv ℝ h y v) 0).comp A.toContinuousLinearMap) 0 := by
      have hA0 : A 0 = 0 := map_zero A
      have h := hdh_fderiv.hasFDerivAt.comp 0 A.toContinuousLinearMap.hasFDerivAt
      rw [hA0] at h
      exact h
    have hdh₁_fderiv : DifferentiableAt ℝ (fun y => fderiv ℝ h₁ y (A.symm v)) 0 := by
      have hdf := (hc₁.1.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0
      exact (ContinuousLinearMap.apply ℝ ℝ (A.symm v)).differentiableAt.comp 0 hdf
    have hfd2_rhs : HasFDerivAt (fun x => ε * fderiv ℝ h₁ x (A.symm v))
        (ε • fderiv ℝ (fun y => fderiv ℝ h₁ y (A.symm v)) 0) 0 :=
      hdh₁_fderiv.hasFDerivAt.const_mul ε
    have hev_v' : (fun x => fderiv ℝ h (A x) v) =ᶠ[nhds 0]
        (fun x => ε * fderiv ℝ h₁ x (A.symm v)) := by
      simpa using hev_v
    have h2eq : fderiv ℝ (fun x => fderiv ℝ h (A x) v) 0 =
        fderiv ℝ (fun x => ε * fderiv ℝ h₁ x (A.symm v)) 0 :=
      hev_v'.fderiv_eq
    rw [hfd2_lhs.fderiv, hfd2_rhs.fderiv] at h2eq
    have happ : fderiv ℝ (fun y => fderiv ℝ h y v) 0 (A (A.symm u)) =
        ε * fderiv ℝ (fun y => fderiv ℝ h₁ y (A.symm v)) 0 (A.symm u) :=
      congrArg (fun L : E2 →L[ℝ] ℝ => L (A.symm u)) h2eq
    rw [A.apply_symm_apply] at happ
    rw [iteratedFDeriv_two_eq_fderiv hc.1 0 u v, happ,
      ← iteratedFDeriv_two_eq_fderiv hc₁.1 0 (A.symm u) (A.symm v),
      hH₁ (A.symm u) (A.symm v), A.symm.inner_map_map, mul_assoc]
  · rintro ⟨c, hH⟩
    exact ⟨Φ, h, hc, c, hH⟩

/-! ### Pillar 4: Supporting hyperplane, outward unit normal (Gauss map), and second fundamental form -/

/-- No interior point of a convex closed body lies on the tangent plane of a `GraphChart`. -/
theorem graphChart_inner_ne_zero_of_mem_interior {K : Set E3}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {p q : E3}
    {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p Φ h) (hq : q ∈ interior K) :
    inner ℝ (q - p) (Φ (e3 2)) ≠ 0 := by
  intro hzero
  obtain ⟨hd, h0, hdf, U, V, hUo, hU0, _, _, hSV⟩ := hc
  have hp_fr : p ∈ frontier K := graphChart_mem ⟨hd, h0, hdf, U, V, hUo, hU0, ‹_›, ‹_›, hSV⟩
  have hpK : p ∈ K := by
    have := hp_fr.1
    rwa [hK_closed.closure_eq] at this
  set v : E2 := proj2 (Φ.symm (q - p))
  have hqp_coord2 : (Φ.symm (q - p)) 2 = 0 := by
    rw [← inner_e3, ← Φ.inner_map_map, Φ.apply_symm_apply]
    exact hzero
  have hqp_eq : q - p = Φ (embed2 v) := by
    have h1 := eq_embed2_add_e3_two (Φ.symm (q - p))
    rw [hqp_coord2, zero_smul, add_zero] at h1
    have h2 := congrArg Φ h1
    simpa [v] using h2
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  obtain ⟨δ, hδ, hball⟩ := hq
  have hball_int : Metric.ball q δ ⊆ interior K :=
    Metric.isOpen_ball.subset_interior_iff.mpr hball
  set n : E3 := Φ (e3 2)
  have hn_norm : ‖n‖ = 1 := by simp [n, norm_e3]
  have hq_plus : q + (δ / 2) • n ∈ interior K := by
    apply hball_int
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hq_minus : q - (δ / 2) • n ∈ interior K := by
    apply hball_int
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn_norm,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hderiv : HasDerivAt (fun t : ℝ => h (t • v)) 0 0 := by
    have hfh : HasFDerivAt h (0 : E2 →L[ℝ] ℝ) ((0 : ℝ) • v) := by
      rw [zero_smul, ← hdf]
      exact (hd.differentiable (by decide) 0).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcomp : HasDerivAt (fun t : ℝ => h (t • v)) ((0 : E2 →L[ℝ] ℝ) v) 0 :=
      hfh.comp_hasDerivAt 0 hline
    exact hcomp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hsmall_slope : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) {0}ᶜ,
      |t⁻¹ * h (t • v)| < δ / 2 := by
    have hmem := hslope (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))
    filter_upwards [hmem] with t ht
    simpa [Metric.mem_ball, dist_zero_right, h0, Real.norm_eq_abs, smul_eq_mul] using ht
  have hsmall_U : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • v ∈ U := by
    have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hU0)
  have hsmall_Ioo : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t < 1 ∧ t • v ∈ U ∧ |t⁻¹ * h (t • v)| < δ / 2 := by
    have h1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have h2 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), t • v ∈ U :=
      nhdsWithin_le_nhds hsmall_U
    have h3 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t⁻¹ * h (t • v)| < δ / 2 :=
      nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht) hsmall_slope
    exact h1.and (h2.and h3)
  have hpos_ev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t :=
    self_mem_nhdsWithin
  obtain ⟨t, ht0, ht1, htvU, htabs⟩ := (hpos_ev.and hsmall_Ioo).exists
  have hht_bound : |h (t • v)| < t * (δ / 2) := by
    rw [abs_mul, abs_inv, abs_of_pos ht0] at htabs
    have := (inv_mul_lt_iff₀ ht0).mp htabs
    linarith
  have hht_lo : -(t * (δ / 2)) < h (t • v) := (abs_lt.mp hht_bound).1
  have hht_hi : h (t • v) < t * (δ / 2) := (abs_lt.mp hht_bound).2
  set a : E3 := (1 - (1 - t)) • (q + (δ / 2) • n) + (1 - t) • p
  set b : E3 := (1 - (1 - t)) • (q - (δ / 2) • n) + (1 - t) • p
  have ha : a ∈ interior K :=
    convex_combo_mem_interior hK_conv hq_plus hpK (sub_nonneg.mpr ht1.le) (by linarith)
  have hb : b ∈ interior K :=
    convex_combo_mem_interior hK_conv hq_minus hpK (sub_nonneg.mpr ht1.le) (by linarith)
  set s : ℝ := (h (t • v) + t * (δ / 2)) / (t * δ)
  have htδ_pos : 0 < t * δ := mul_pos ht0 hδ
  have hs0 : 0 ≤ s := div_nonneg (by linarith) htδ_pos.le
  have hs1 : s ≤ 1 := (div_le_one htδ_pos).mpr (by linarith)
  have hcomb : (1 - s) • b + s • a ∈ interior K :=
    hK_conv.interior hb ha (sub_nonneg.mpr hs1) hs0 (sub_add_cancel 1 s)
  have hcomb_eq : (1 - s) • b + s • a = chartPoint p Φ h (t • v) := by
    have ha' : a = p + t • (q - p) + (t * (δ / 2)) • n := by
      simp only [a, sub_sub_cancel, smul_add, smul_sub, sub_smul, one_smul, smul_smul]
      abel
    have hb' : b = p + t • (q - p) - (t * (δ / 2)) • n := by
      simp only [b, sub_sub_cancel, smul_sub, sub_smul, one_smul, smul_smul]
      abel
    have hcoef : (s - (1 - s)) * (t * (δ / 2)) = h (t • v) := by
      have hne : t * δ ≠ 0 := htδ_pos.ne'
      dsimp only [s]
      field_simp [hne]
      ring
    rw [ha', hb', chartPoint_eq_embed2, map_add, map_smul, map_smul, map_smul, hqp_eq]
    have hstep : (1 - s) • (p + t • Φ (embed2 v) - (t * (δ / 2)) • n) +
        s • (p + t • Φ (embed2 v) + (t * (δ / 2)) • n) =
        p + (t • Φ (embed2 v) + ((s - (1 - s)) * (t * (δ / 2))) • n) := by
      module
    rw [hstep, hcoef]
  rw [hcomb_eq] at hcomb
  have hmem_fr : chartPoint p Φ h (t • v) ∈ frontier K := by
    have hm : chartPoint p Φ h (t • v) ∈ chartPoint p Φ h '' U := Set.mem_image_of_mem _ htvU
    rw [← hSV] at hm
    exact hm.1
  exact hmem_fr.2 hcomb

/-- Every boundary point of a compact convex body containing `0` in its interior admits an
outward-oriented `GraphChart` (i.e. with `inner p (Φ (e3 2)) > 0`). -/
theorem exists_outward_graphChart {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    {p : E3} (hchart : ∃ Φ h, GraphChart (frontier K) p Φ h) :
    ∃ Φ h, GraphChart (frontier K) p Φ h ∧ 0 < inner ℝ p (Φ (e3 2)) := by
  obtain ⟨Φ, h, hc⟩ := hchart
  have hne : inner ℝ ((0 : E3) - p) (Φ (e3 2)) ≠ 0 :=
    graphChart_inner_ne_zero_of_mem_interior hK_comp.isClosed hK_conv hc h0
  rw [zero_sub, inner_neg_left, neg_ne_zero] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨reflectZ.trans Φ, fun x => -h x, graphChart_flip hc, ?_⟩
    simp only [LinearIsometryEquiv.trans_apply, reflectZ_e3_two, map_neg, inner_neg_right]
    linarith
  · exact ⟨Φ, h, hc, hgt⟩

/-- An outward-oriented `GraphChart` defines a strict supporting hyperplane on `interior K`
and a supporting hyperplane on `K`. -/
theorem graphChart_supporting_interior {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p Φ h) (hpos : 0 < inner ℝ p (Φ (e3 2)))
    {q : E3} (hq : q ∈ interior K) :
    inner ℝ (q - p) (Φ (e3 2)) < 0 := by
  by_contra hge
  push Not at hge
  have hne : inner ℝ (q - p) (Φ (e3 2)) ≠ 0 :=
    graphChart_inner_ne_zero_of_mem_interior hK_comp.isClosed hK_conv hc hq
  have hgt : 0 < inner ℝ (q - p) (Φ (e3 2)) := lt_of_le_of_ne hge (Ne.symm hne)
  let f : ℝ → ℝ := fun t => inner ℝ (t • q - p) (Φ (e3 2))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hcont : Continuous f := by
      have : Continuous (fun t : ℝ => t • q - p) :=
        (continuous_id.smul continuous_const).sub continuous_const
      exact this.inner continuous_const
    exact hcont.continuousOn
  have hf0 : f 0 < 0 := by
    simp only [f, zero_smul, zero_sub, inner_neg_left]
    linarith
  have hf1 : 0 < f 1 := by simpa [f] using hgt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨hf0.le, hf1.le⟩
  obtain ⟨t, htIcc, hft⟩ := intermediate_value_Icc zero_le_one hf_cont h0_mem
  have htq : t • q ∈ interior K := by
    have hcomb := hK_conv.interior h0 hq (sub_nonneg.mpr htIcc.2) htIcc.1 (sub_add_cancel 1 t)
    simpa using hcomb
  exact graphChart_inner_ne_zero_of_mem_interior hK_comp.isClosed hK_conv hc htq hft

theorem graphChart_supporting {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    {p : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p Φ h) (hpos : 0 < inner ℝ p (Φ (e3 2)))
    {q : E3} (hq : q ∈ K) :
    inner ℝ (q - p) (Φ (e3 2)) ≤ 0 := by
  have hcl : q ∈ closure (interior K) := convex_subset_closure_interior hK_conv h0 hq
  have hcont : Continuous (fun x : E3 => inner ℝ (x - p) (Φ (e3 2))) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hclosed : IsClosed {x : E3 | inner ℝ (x - p) (Φ (e3 2)) ≤ 0} :=
    isClosed_le hcont continuous_const
  have hsub : interior K ⊆ {x : E3 | inner ℝ (x - p) (Φ (e3 2)) ≤ 0} := fun x hx =>
    (graphChart_supporting_interior hK_comp hK_conv h0 hc hpos hx).le
  exact closure_minimal hsub hclosed hcl

/-- Uniqueness of the supporting outward unit normal at a `GraphChart` point. -/
theorem outwardNormal_unique {K : Set E3}
    (hK_comp : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    {p w : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p Φ h) (hpos : 0 < inner ℝ p (Φ (e3 2)))
    (hw_norm : ‖w‖ = 1) (hw_supp : ∀ q ∈ K, inner ℝ (q - p) w ≤ 0) :
    w = Φ (e3 2) := by
  obtain ⟨hd, hh0, hdf, U, V, hUo, hU0, _, _, hSV⟩ := hc
  have horth : ∀ v : E2, inner ℝ (Φ (embed2 v)) w = 0 := by
    intro v
    let γ : ℝ → E3 := fun t => chartPoint p Φ h (t • v)
    let g : ℝ → ℝ := fun t => inner ℝ (γ t - p) w
    have hg_max : IsLocalMax g 0 := by
      have h1 : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • v ∈ U := by
        have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hU0)
      filter_upwards [h1] with t ht
      have hmem : γ t ∈ frontier K := by
        have hm : γ t ∈ chartPoint p Φ h '' U := Set.mem_image_of_mem _ ht
        rw [← hSV] at hm
        exact hm.1
      have hKmem : γ t ∈ K := by
        have := hmem.1
        rwa [hK_comp.isClosed.closure_eq] at this
      have hg0 : g 0 = 0 := by simp [g, γ, chartPoint_zero p Φ h hh0]
      rw [hg0]
      exact hw_supp (γ t) hKmem
    have hγ_deriv : HasDerivAt γ (Φ (embed2 v)) 0 := by
      have hfd1 : HasFDerivAt (chartPoint p Φ h)
          (Φ.toContinuousLinearMap.comp embed2) ((0 : ℝ) • v) := by
        rw [zero_smul]
        have h' := hasFDerivAt_chartPoint (p := p) (Φ := Φ)
          (hd.differentiable (by decide) 0)
        rwa [hdf, ContinuousLinearMap.zero_smulRight, add_zero] at h'
      have hline : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact hfd1.comp_hasDerivAt 0 hline
    have hg_deriv : HasDerivAt g (inner ℝ (Φ (embed2 v)) w) 0 := by
      have hsub := hγ_deriv.sub_const p
      have hclm := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hsub
      have hg_eq : g = (fun y => inner ℝ w y) ∘ (fun t => γ t - p) := by
        funext t
        simp [g, real_inner_comm]
      rw [hg_eq, real_inner_comm]
      exact hclm
    exact hg_max.hasDerivAt_eq_zero hg_deriv
  set u : E3 := Φ.symm w
  have hu0 : u 0 = 0 := by
    have h' := horth (e2 0)
    rw [← Φ.symm.inner_map_map, Φ.symm_apply_apply] at h'
    have hemb : embed2 (e2 0) = e3 0 := by ext i; fin_cases i <;> simp [e2_apply, e3_apply]
    rw [hemb, inner_e3_left] at h'
    exact h'
  have hu1 : u 1 = 0 := by
    have h' := horth (e2 1)
    rw [← Φ.symm.inner_map_map, Φ.symm_apply_apply] at h'
    have hemb : embed2 (e2 1) = e3 1 := by ext i; fin_cases i <;> simp [e2_apply, e3_apply]
    rw [hemb, inner_e3_left] at h'
    exact h'
  have hunorm : ‖u‖ = 1 := by simp [u, hw_norm]
  have hu2_sq : (u 2) ^ 2 = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hunorm]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] at hsq
    simp only [star_trivial, hu0, hu1, mul_zero, zero_add] at hsq
    nlinarith
  have hu2 : u 2 = 1 ∨ u 2 = -1 := by
    have : (u 2 - 1) * (u 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith
  have hw_pos : 0 < inner ℝ p w := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
    obtain ⟨δ, hδ, hball⟩ := h0
    have hmem : (δ / 2) • w ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, hw_norm, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hsupp := hw_supp ((δ / 2) • w) hmem
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hw_norm] at hsupp
    norm_num at hsupp
    linarith
  rcases hu2 with h' | h'
  · have hu_eq : u = e3 2 := by ext i; fin_cases i <;> simp [hu0, hu1, h', e3_apply]
    calc w = Φ u := (Φ.apply_symm_apply w).symm
      _ = Φ (e3 2) := by rw [hu_eq]
  · exfalso
    have hu_eq : u = -e3 2 := by ext i; fin_cases i <;> simp [hu0, hu1, h', e3_apply]
    have hw_eq : w = -Φ (e3 2) := by
      calc w = Φ u := (Φ.apply_symm_apply w).symm
        _ = -Φ (e3 2) := by rw [hu_eq, map_neg]
    rw [hw_eq, inner_neg_right] at hw_pos
    linarith

/-- Chosen outward-oriented `GraphChart` rotation at `p ∈ frontier K`. -/
noncomputable def outwardPhi {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : E3 ≃ₗᵢ[ℝ] E3 :=
  Classical.choose (exists_outward_graphChart hK_comp hK_conv h0 (hcharts p.1 p.2))

/-- Chosen outward-oriented `GraphChart` height function at `p ∈ frontier K`. -/
noncomputable def outwardH {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : E2 → ℝ :=
  Classical.choose (Classical.choose_spec
    (exists_outward_graphChart hK_comp hK_conv h0 (hcharts p.1 p.2)))

lemma outwardChart_spec {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    GraphChart (frontier K) p.1 (outwardPhi hK_comp hK_conv h0 hcharts p)
      (outwardH hK_comp hK_conv h0 hcharts p) ∧
    0 < inner ℝ p.1 (outwardPhi hK_comp hK_conv h0 hcharts p (e3 2)) :=
  Classical.choose_spec (Classical.choose_spec
    (exists_outward_graphChart hK_comp hK_conv h0 (hcharts p.1 p.2)))

/-- The outward unit normal (Gauss map) on `frontier K`. -/
noncomputable def outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : E3 :=
  outwardPhi hK_comp hK_conv h0 hcharts p (e3 2)

lemma norm_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : ‖outwardNormal hK_comp hK_conv h0 hcharts p‖ = 1 := by
  simp [outwardNormal, norm_e3]

lemma inner_pos_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : 0 < inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) :=
  (outwardChart_spec hK_comp hK_conv h0 hcharts p).2

lemma outwardNormal_supporting {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {q : E3} (hq : q ∈ K) :
    inner ℝ (q - p.1) (outwardNormal hK_comp hK_conv h0 hcharts p) ≤ 0 :=
  graphChart_supporting hK_comp hK_conv h0
    (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
    (outwardChart_spec hK_comp hK_conv h0 hcharts p).2 hq

lemma outwardNormal_eq_of_outward_graphChart {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p.1 Φ h) (hpos : 0 < inner ℝ p.1 (Φ (e3 2))) :
    outwardNormal hK_comp hK_conv h0 hcharts p = Φ (e3 2) :=
  outwardNormal_unique hK_comp h0 hc hpos
    (norm_outwardNormal hK_comp hK_conv h0 hcharts p)
    (fun _ hq => outwardNormal_supporting hK_comp hK_conv h0 hcharts p hq)

/-- The Gauss map `outwardNormal` is continuous on `frontier K`. -/
theorem continuous_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (outwardNormal hK_comp hK_conv h0 hcharts) := by
  let N := outwardNormal hK_comp hK_conv h0 hcharts
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  choose u hu_lt hu_ge using fun n : ℕ => hfar (((n : ℝ) + 1)⁻¹) (by positivity)
  have hu_lim : Filter.Tendsto (fun n => (u n : E3)) Filter.atTop (nhds p.1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_gt δ⁻¹
    refine ⟨M, fun n hn => ?_⟩
    have hlt : dist (u n : E3) p.1 < ((n : ℝ) + 1)⁻¹ := hu_lt n
    have h1 : ((n : ℝ) + 1)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ]
      have hn' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact lt_trans hlt h1
  have hmem_sphere : ∀ n : ℕ, N (u n) ∈ Metric.sphere (0 : E3) 1 := fun n => by
    simp [N, norm_outwardNormal]
  obtain ⟨w, hw_mem, ψ, hψ_strict, hw_lim⟩ :=
    (isCompact_sphere (0 : E3) 1).tendsto_subseq hmem_sphere
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_mem
  have hu_sub : Filter.Tendsto (fun k => (u (ψ k) : E3)) Filter.atTop (nhds p.1) :=
    hu_lim.comp hψ_strict.tendsto_atTop
  have hw_supp : ∀ q ∈ K, inner ℝ (q - p.1) w ≤ 0 := by
    intro q hq
    have hlim : Filter.Tendsto (fun k => inner ℝ (q - (u (ψ k) : E3)) (N (u (ψ k))))
        Filter.atTop (nhds (inner ℝ (q - p.1) w)) :=
      (tendsto_const_nhds.sub hu_sub).inner hw_lim
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k =>
      outwardNormal_supporting hK_comp hK_conv h0 hcharts (u (ψ k)) hq)
  have hw_eq : w = N p :=
    outwardNormal_unique hK_comp h0
      (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
      (outwardChart_spec hK_comp hK_conv h0 hcharts p).2
      hw_norm hw_supp
  have hdist_lim : Filter.Tendsto (fun k => dist (N (u (ψ k))) (N p))
      Filter.atTop (nhds (dist w (N p))) :=
    hw_lim.dist tendsto_const_nhds
  have hge : ε ≤ dist w (N p) :=
    ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k => hu_ge (ψ k))
  rw [hw_eq, dist_self] at hge
  linarith

/-! ### Pillar 5: Intrinsic second fundamental form, chart continuity, and traceless umbilic tensor -/

/-- Orthogonal projection of `u ∈ E3` onto the tangent plane `N(p)ᗮ`. -/
noncomputable def projTangent {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u : E3) : E3 :=
  u - inner ℝ u (outwardNormal hK_comp hK_conv h0 hcharts p) •
    outwardNormal hK_comp hK_conv h0 hcharts p

lemma inner_projTangent_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u : E3) :
    inner ℝ (projTangent hK_comp hK_conv h0 hcharts p u)
      (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
  simp only [projTangent, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
    norm_outwardNormal, one_pow, mul_one, starRingEnd_apply, star_trivial, sub_self]

lemma projTangent_eq_self_of_orth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {u : E3}
    (hu : inner ℝ u (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    projTangent hK_comp hK_conv h0 hcharts p u = u := by
  simp [projTangent, hu]

lemma projTangent_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    projTangent hK_comp hK_conv h0 hcharts p (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
  simp [projTangent, norm_outwardNormal]

lemma projTangent_add {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) :
    projTangent hK_comp hK_conv h0 hcharts p (u + v) =
      projTangent hK_comp hK_conv h0 hcharts p u +
      projTangent hK_comp hK_conv h0 hcharts p v := by
  simp only [projTangent, inner_add_left, add_smul]
  abel

lemma projTangent_smul {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (c : ℝ) (u : E3) :
    projTangent hK_comp hK_conv h0 hcharts p (c • u) =
      c • projTangent hK_comp hK_conv h0 hcharts p u := by
  simp only [projTangent, inner_smul_left, starRingEnd_apply, star_trivial, smul_sub, smul_smul]

lemma continuous_projTangent {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (fun pu : frontier K × E3 => projTangent hK_comp hK_conv h0 hcharts pu.1 pu.2) := by
  have hN : Continuous (fun pu : frontier K × E3 =>
      outwardNormal hK_comp hK_conv h0 hcharts pu.1) :=
    (continuous_outwardNormal hK_comp hK_conv h0 hcharts).comp continuous_fst
  have hinner : Continuous (fun pu : frontier K × E3 =>
      inner ℝ pu.2 (outwardNormal hK_comp hK_conv h0 hcharts pu.1)) :=
    continuous_snd.inner hN
  exact continuous_snd.sub (hinner.smul hN)

lemma phi_embed2_proj2_eq_projTangent {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3}
    (hΦ : Φ (e3 2) = outwardNormal hK_comp hK_conv h0 hcharts p) (u : E3) :
    Φ (embed2 (proj2 (Φ.symm u))) = projTangent hK_comp hK_conv h0 hcharts p u := by
  have hdecomp := eq_embed2_add_e3_two (Φ.symm u)
  have hcoord : (Φ.symm u) 2 = inner ℝ u (outwardNormal hK_comp hK_conv h0 hcharts p) := by
    rw [← inner_e3, ← Φ.inner_map_map, Φ.apply_symm_apply, hΦ]
  have h1 := congrArg Φ hdecomp
  rw [Φ.apply_symm_apply, map_add, map_smul, hcoord, hΦ] at h1
  exact eq_sub_of_add_eq h1.symm

lemma proj2_symm_projTangent {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3}
    (hΦ : Φ (e3 2) = outwardNormal hK_comp hK_conv h0 hcharts p) (u : E3) :
    proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts p u)) = proj2 (Φ.symm u) := by
  rw [← phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p hΦ u,
    Φ.symm_apply_apply, proj2_embed2]

/-- Intrinsic second fundamental form at `p ∈ frontier K`, extended by `0` along `N(p)`. -/
noncomputable def secondFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) : ℝ :=
  -iteratedFDeriv ℝ 2 (outwardH hK_comp hK_conv h0 hcharts p) 0
    ![proj2 ((outwardPhi hK_comp hK_conv h0 hcharts p).symm u),
      proj2 ((outwardPhi hK_comp hK_conv h0 hcharts p).symm v)]

lemma iteratedFDeriv_two_symm {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) (x u v : E2) :
    iteratedFDeriv ℝ 2 h x ![u, v] = iteratedFDeriv ℝ 2 h x ![v, u] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) u v

lemma secondFF_symm {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u v =
      secondFF hK_comp hK_conv h0 hcharts p v u := by
  unfold secondFF
  rw [iteratedFDeriv_two_symm (outwardChart_spec hK_comp hK_conv h0 hcharts p).1.1]

lemma secondFF_add_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u₁ u₂ v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p (u₁ + u₂) v =
      secondFF hK_comp hK_conv h0 hcharts p u₁ v +
      secondFF hK_comp hK_conv h0 hcharts p u₂ v := by
  unfold secondFF
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_add, FunLike.coe_add, Pi.add_apply]
  ring

lemma secondFF_smul_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (c : ℝ) (u v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p (c • u) v =
      c * secondFF hK_comp hK_conv h0 hcharts p u v := by
  unfold secondFF
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma secondFF_add_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v₁ v₂ : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u (v₁ + v₂) =
      secondFF hK_comp hK_conv h0 hcharts p u v₁ +
      secondFF hK_comp hK_conv h0 hcharts p u v₂ := by
  rw [secondFF_symm, secondFF_add_left, secondFF_symm, secondFF_symm _ _ _ _ p v₂ u]

lemma secondFF_smul_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (c : ℝ) (u v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u (c • v) =
      c * secondFF hK_comp hK_conv h0 hcharts p u v := by
  rw [secondFF_symm, secondFF_smul_left, secondFF_symm]

lemma secondFF_zero_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p 0 v = 0 := by
  have := secondFF_smul_left hK_comp hK_conv h0 hcharts p 0 0 v
  simpa using this

lemma secondFF_zero_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u 0 = 0 := by
  rw [secondFF_symm, secondFF_zero_left]

lemma secondFF_normal_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p
      (outwardNormal hK_comp hK_conv h0 hcharts p) v = 0 := by
  unfold secondFF outwardNormal
  simp only [LinearIsometryEquiv.symm_apply_apply, proj2_e3_two,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    zero_apply, neg_zero]

lemma secondFF_normal_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u
      (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
  rw [secondFF_symm, secondFF_normal_left]

lemma secondFF_projTangent {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p
      (projTangent hK_comp hK_conv h0 hcharts p u)
      (projTangent hK_comp hK_conv h0 hcharts p v) =
    secondFF hK_comp hK_conv h0 hcharts p u v := by
  unfold secondFF
  rw [proj2_symm_projTangent hK_comp hK_conv h0 hcharts p rfl u,
    proj2_symm_projTangent hK_comp hK_conv h0 hcharts p rfl v]

/-- Chart independence of `secondFF`: any outward-oriented `GraphChart` computes the same form. -/
theorem secondFF_eq_of_outward_graphChart {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    (hc : GraphChart (frontier K) p.1 Φ h) (hpos : 0 < inner ℝ p.1 (Φ (e3 2)))
    (u v : E3) :
    secondFF hK_comp hK_conv h0 hcharts p u v =
      -iteratedFDeriv ℝ 2 h 0 ![proj2 (Φ.symm u), proj2 (Φ.symm v)] := by
  have hc_p := (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
  set Φ_p := outwardPhi hK_comp hK_conv h0 hcharts p
  set h_p := outwardH hK_comp hK_conv h0 hcharts p
  obtain ⟨A, ε, hε, hΦ_eq, hA_emb, hev⟩ := graphChart_transition hc_p hc
  have hnorm_eq : Φ_p (e3 2) = Φ (e3 2) :=
    outwardNormal_eq_of_outward_graphChart hK_comp hK_conv h0 hcharts p hc hpos
  have hε1 : ε = 1 := by
    rcases hε with rfl | rfl
    · rfl
    · exfalso
      rw [neg_one_smul] at hΦ_eq
      have h2 : Φ_p (e3 2) = -Φ_p (e3 2) := hnorm_eq.trans hΦ_eq
      have h0e : Φ_p (e3 2) = 0 := by
        have : Φ_p (e3 2) + Φ_p (e3 2) = 0 := by
          calc Φ_p (e3 2) + Φ_p (e3 2) = Φ_p (e3 2) + (-Φ_p (e3 2)) := by nth_rw 2 [h2]
            _ = 0 := add_neg_cancel _
        have h2s : (2 : ℝ) • Φ_p (e3 2) = 0 := by rwa [two_smul]
        exact (smul_eq_zero.mp h2s).resolve_left (by norm_num)
      have hn : ‖Φ_p (e3 2)‖ = 1 := by simp [norm_e3]
      rw [h0e, norm_zero] at hn
      norm_num at hn
  subst hε1
  have hproj_eq : ∀ w : E3, proj2 (Φ.symm w) = A (proj2 (Φ_p.symm w)) := by
    intro w
    have hdecomp := eq_embed2_add_e3_two (Φ_p.symm w)
    have hw : Φ.symm w = embed2 (A (proj2 (Φ_p.symm w))) + (Φ_p.symm w) 2 • e3 2 := by
      calc Φ.symm w = Φ.symm (Φ_p (Φ_p.symm w)) := by rw [Φ_p.apply_symm_apply]
        _ = Φ.symm (Φ_p (embed2 (proj2 (Φ_p.symm w)) + (Φ_p.symm w) 2 • e3 2)) := by
            rw [← hdecomp]
        _ = Φ.symm (Φ_p (embed2 (proj2 (Φ_p.symm w)))) +
            (Φ_p.symm w) 2 • Φ.symm (Φ_p (e3 2)) := by simp [map_add, map_smul]
        _ = embed2 (A (proj2 (Φ_p.symm w))) + (Φ_p.symm w) 2 • e3 2 := by
            rw [hA_emb, hnorm_eq, Φ.symm_apply_apply]
    rw [hw, map_add, map_smul, proj2_embed2, proj2_e3_two, smul_zero, add_zero]
  have hcomp : (fun x => h (A x)) =ᶠ[nhds 0] h_p :=
    hev.mono fun _ hx => by simpa using hx
  have hfd1 : ∀ᶠ x in nhds (0 : E2), fderiv ℝ (fun y => h (A y)) x = fderiv ℝ h_p x :=
    hcomp.eventuallyEq_nhds.mono (fun _ hx => hx.fderiv_eq)
  have hfd_lhs : ∀ x w : E2, fderiv ℝ (fun y => h (A y)) x w = fderiv ℝ h (A x) (A w) := by
    intro x w
    have hdh : DifferentiableAt ℝ h (A x) := hc.1.differentiable (by decide) (A x)
    have hfd : HasFDerivAt (fun y => h (A y))
        ((fderiv ℝ h (A x)).comp A.toContinuousLinearMap) x :=
      hdh.hasFDerivAt.comp x A.toContinuousLinearMap.hasFDerivAt
    rw [hfd.fderiv]
    rfl
  set x0 : E2 := proj2 (Φ_p.symm u)
  set y0 : E2 := proj2 (Φ_p.symm v)
  have hev_y : (fun x => fderiv ℝ h (A x) (A y0)) =ᶠ[nhds 0] (fun x => fderiv ℝ h_p x y0) := by
    filter_upwards [hfd1] with x hx
    have hxy := congrArg (fun L : E2 →L[ℝ] ℝ => L y0) hx
    rwa [hfd_lhs] at hxy
  have hdh_fderiv : DifferentiableAt ℝ (fun y => fderiv ℝ h y (A y0)) (A 0) := by
    have hdf := (hc.1.fderiv_right (m := 1) (by decide)).differentiable (by decide) (A 0)
    exact (ContinuousLinearMap.apply ℝ ℝ (A y0)).differentiableAt.comp (A 0) hdf
  have hfd2_lhs : HasFDerivAt (fun x => fderiv ℝ h (A x) (A y0))
      ((fderiv ℝ (fun y => fderiv ℝ h y (A y0)) 0).comp A.toContinuousLinearMap) 0 := by
    have hA0 : A 0 = 0 := map_zero A
    have h' := hdh_fderiv.hasFDerivAt.comp 0 A.toContinuousLinearMap.hasFDerivAt
    rwa [hA0] at h'
  have h2eq : fderiv ℝ (fun x => fderiv ℝ h (A x) (A y0)) 0 =
      fderiv ℝ (fun x => fderiv ℝ h_p x y0) 0 := hev_y.fderiv_eq
  rw [hfd2_lhs.fderiv] at h2eq
  have happ : fderiv ℝ (fun y => fderiv ℝ h y (A y0)) 0 (A x0) =
      fderiv ℝ (fun x => fderiv ℝ h_p x y0) 0 x0 :=
    congrArg (fun L : E2 →L[ℝ] ℝ => L x0) h2eq
  unfold secondFF
  rw [hproj_eq u, hproj_eq v, iteratedFDeriv_two_eq_fderiv hc.1 0 (A x0) (A y0),
    iteratedFDeriv_two_eq_fderiv hc_p.1 0 x0 y0, happ]

/-- Convexity implies the second fundamental form is positive semidefinite. -/
theorem secondFF_nonneg {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u : E3) :
    0 ≤ secondFF hK_comp hK_conv h0 hcharts p u u := by
  have hc := (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
  have hpos := (outwardChart_spec hK_comp hK_conv h0 hcharts p).2
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  set h := outwardH hK_comp hK_conv h0 hcharts p
  set v : E2 := proj2 (Φ.symm u)
  obtain ⟨hd, hh0, hdf, U, V, hUo, hU0, _, _, hSV⟩ := hc
  unfold secondFF
  suffices hle : iteratedFDeriv ℝ 2 h 0 ![v, v] ≤ 0 by linarith
  by_contra hgt
  push Not at hgt
  let g : ℝ → ℝ := fun t => h (t • v)
  let g' : ℝ → ℝ := fun t => fderiv ℝ h (t • v) v
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hfh := (hd.differentiable (by decide) (t • v)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact hfh.comp_hasDerivAt t hline
  have hg'_deriv : HasDerivAt g' (iteratedFDeriv ℝ 2 h 0 ![v, v]) 0 := by
    have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ h y v) ((0 : ℝ) • v) := by
      have hdf2 := (hd.fderiv_right (m := 1) (by decide)).differentiable (by decide) ((0 : ℝ) • v)
      exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp _ hdf2
    have hline : HasDerivAt (fun s : ℝ => s • v) v (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hc2 := h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    rw [zero_smul, ← iteratedFDeriv_two_eq_fderiv hd 0 v v] at hc2
    exact hc2
  have hg'0 : g' 0 = 0 := by simp [g', hdf]
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg'_deriv
  have hpos_g' : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < g' t := by
    have hmem := hslope (Ioi_mem_nhds hgt)
    have hmono := nhdsWithin_mono (0 : ℝ) (fun t (ht : 0 < t) => ne_of_gt ht) hmem
    filter_upwards [hmono, self_mem_nhdsWithin] with t ht ht0
    simp only [Set.mem_preimage, Set.mem_Ioi, hg'0, zero_add, sub_zero, smul_eq_mul] at ht
    have hmul : 0 < t * (t⁻¹ * g' t) := mul_pos ht0 ht
    rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  have hU_ev : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • v ∈ U := by
    have hcont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hU0)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hpos_g'
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hpos_g'
  rw [Metric.eventually_nhds_iff] at hU_ev
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := hU_ev
  set t : ℝ := min δ₁ δ₂ / 2
  have ht0 : 0 < t := by positivity
  have ht_lt1 : t < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have ht_lt2 : t < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  have hcont_g : ContinuousOn g (Set.Icc 0 t) :=
    (hd.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hdiff_g : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g (g' s) s := fun s _ => hg_deriv s
  obtain ⟨c, hcIoo, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' ht0 hcont_g hdiff_g
  have hc_pos : 0 < g' c := by
    apply hδ₁_spec
    refine ⟨?_, hcIoo.1⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hcIoo.1.le]
    exact lt_trans hcIoo.2 ht_lt1
  have hg0 : g 0 = 0 := by simp [g, hh0]
  have hgt_pos : 0 < g t := by
    have : (g t - g 0) / (t - 0) = g' c := hslope_eq.symm
    rw [hg0, sub_zero, sub_zero, div_eq_iff ht0.ne'] at this
    rw [this]
    exact mul_pos hc_pos ht0
  have htvU : t • v ∈ U := by
    apply hδ₂_spec
    rw [dist_zero_right, Real.norm_of_nonneg ht0.le]
    exact ht_lt2
  have hmemK : chartPoint p.1 Φ h (t • v) ∈ K := by
    have hm : chartPoint p.1 Φ h (t • v) ∈ chartPoint p.1 Φ h '' U := Set.mem_image_of_mem _ htvU
    rw [← hSV] at hm
    have hfr := hm.1.1
    rwa [hK_comp.isClosed.closure_eq] at hfr
  have hsupp := graphChart_supporting hK_comp hK_conv h0
    (outwardChart_spec hK_comp hK_conv h0 hcharts p).1 hpos hmemK
  have hinner : inner ℝ (chartPoint p.1 Φ h (t • v) - p.1) (Φ (e3 2)) = g t := by
    rw [chartPoint_eq_embed2, add_sub_cancel_left, Φ.inner_map_map, inner_add_left,
      inner_embed2_e3_two, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, norm_e3]
    simp [g]
  linarith

/-- Gradient vector in `E2` representing `fderiv ℝ h x`. -/
noncomputable def gradH (h : E2 → ℝ) (x : E2) : E2 :=
  (fderiv ℝ h x (e2 0)) • e2 0 + (fderiv ℝ h x (e2 1)) • e2 1

lemma inner_gradH (h : E2 → ℝ) (x v : E2) :
    inner ℝ (gradH h x) v = fderiv ℝ h x v := by
  have hv : v = v 0 • e2 0 + v 1 • e2 1 := by
    ext i; fin_cases i <;> simp [e2_apply]
  nth_rw 2 [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [gradH, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_apply, ite_true]
  norm_num

lemma continuous_gradH {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) : Continuous (gradH h) := by
  have hfd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by decide)
  exact (((ContinuousLinearMap.apply ℝ ℝ (e2 0)).continuous.comp hfd).smul continuous_const).add
    (((ContinuousLinearMap.apply ℝ ℝ (e2 1)).continuous.comp hfd).smul continuous_const)

/-- Unnormalized outward normal `Φ(e₃ - embed2(∇h(x)))` in a graph chart. -/
noncomputable def chartRawNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) : E3 :=
  Φ (e3 2 - embed2 (gradH h x))

lemma norm_chartRawNormal_ge_one (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    1 ≤ ‖chartRawNormal Φ h x‖ := by
  have hsq : 1 ≤ ‖chartRawNormal Φ h x‖ ^ 2 := by
    have horth : inner ℝ (e3 2) (embed2 (gradH h x)) = 0 := by
      rw [real_inner_comm, inner_embed2_e3_two]
    rw [chartRawNormal, Φ.norm_map, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, norm_e3, one_pow,
      horth, inner_embed2_e3_two,
      real_inner_self_eq_norm_sq, norm_embed2]
    nlinarith [sq_nonneg ‖gradH h x‖]
  nlinarith [norm_nonneg (chartRawNormal Φ h x)]

lemma chartRawNormal_ne_zero (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    chartRawNormal Φ h x ≠ 0 := by
  have h1 := norm_chartRawNormal_ge_one Φ h x
  intro hz
  rw [hz, norm_zero] at h1
  linarith

/-- Unit normal `‖chartRawNormal‖⁻¹ • chartRawNormal` in a graph chart. -/
noncomputable def chartUnitNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) : E3 :=
  ‖chartRawNormal Φ h x‖⁻¹ • chartRawNormal Φ h x

lemma norm_chartUnitNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) (h : E2 → ℝ) (x : E2) :
    ‖chartUnitNormal Φ h x‖ = 1 := by
  rw [chartUnitNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (chartRawNormal_ne_zero Φ h x))]

lemma continuous_chartRawNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (chartRawNormal Φ h) :=
  Φ.continuous.comp (continuous_const.sub (embed2.continuous.comp (continuous_gradH hh)))

lemma continuous_chartUnitNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (chartUnitNormal Φ h) :=
  ((continuous_norm.comp (continuous_chartRawNormal Φ hh)).inv₀
    (fun x => norm_ne_zero_iff.mpr (chartRawNormal_ne_zero Φ h x))).smul
    (continuous_chartRawNormal Φ hh)

lemma chartUnitNormal_zero (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ} (hdf : fderiv ℝ h 0 = 0) :
    chartUnitNormal Φ h 0 = Φ (e3 2) := by
  have hg0 : gradH h 0 = 0 := by simp [gradH, hdf]
  have hraw : chartRawNormal Φ h 0 = Φ (e3 2) := by
    simp [chartRawNormal, hg0]
  rw [chartUnitNormal, hraw, Φ.norm_map, norm_e3, inv_one, one_smul]

/-- Explicit outward normal at any chart point `q = chartPoint p₀ Φ h x` where `<q, chartUnitNormal> > 0`. -/
lemma outwardNormal_chartPoint {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p₀ : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    {U : Set E2} {V : Set E3}
    (hh : ContDiff ℝ 2 h) (hUo : IsOpen U)
    (hSV : frontier K ∩ V = chartPoint p₀ Φ h '' U)
    {x : E2} (hxU : x ∈ U)
    (hpos_x : 0 < inner ℝ (chartPoint p₀ Φ h x) (chartUnitNormal Φ h x)) :
    let q : frontier K := ⟨chartPoint p₀ Φ h x, by
      have hm : chartPoint p₀ Φ h x ∈ chartPoint p₀ Φ h '' U := Set.mem_image_of_mem _ hxU
      rw [← hSV] at hm; exact hm.1⟩
    outwardNormal hK_comp hK_conv h0 hcharts q = chartUnitNormal Φ h x := by
  intro q
  have hcq := (outwardChart_spec hK_comp hK_conv h0 hcharts q).1
  have hpos_q := (outwardChart_spec hK_comp hK_conv h0 hcharts q).2
  set Φ_q := outwardPhi hK_comp hK_conv h0 hcharts q
  set h_q := outwardH hK_comp hK_conv h0 hcharts q
  obtain ⟨hdq, hq0, hdfq, U_q, V_q, _, _, hVqo, hqVq, hSVq⟩ := hcq
  have horth : ∀ v : E2,
      inner ℝ (Φ_q (e3 2)) (Φ (embed2 v + (fderiv ℝ h x v) • e3 2)) = 0 := by
    intro v
    let γ : ℝ → E3 := fun t => chartPoint p₀ Φ h (x + t • v)
    let w : ℝ → E2 := fun t => proj2 (Φ_q.symm (γ t - q.1))
    have hγ0 : γ 0 = q.1 := by simp [γ, q]
    have hw0 : w 0 = 0 := by simp [w, hγ0]
    have hγ_cont : Continuous γ :=
      (continuous_chartPoint hh.continuous).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), γ t ∈ frontier K ∩ V_q := by
      have h1 : ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • v ∈ U := by
        have hc : Continuous (fun t : ℝ => x + t • v) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact hc.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hxU)
      have h2 : ∀ᶠ t : ℝ in nhds (0 : ℝ), γ t ∈ V_q :=
        hγ_cont.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hVqo.mem_nhds hqVq)
      filter_upwards [h1, h2] with t ht1 ht2
      have hfr : γ t ∈ frontier K := by
        have hm : γ t ∈ chartPoint p₀ Φ h '' U := Set.mem_image_of_mem _ ht1
        rw [← hSV] at hm
        exact hm.1
      exact ⟨hfr, ht2⟩
    have heq : (fun t => (Φ_q.symm (γ t - q.1)) 2) =ᶠ[nhds 0] (fun t => h_q (w t)) := by
      filter_upwards [hmem] with t ht
      rw [hSVq] at ht
      obtain ⟨y, _, hy⟩ := ht
      have hwy : w t = y := by simp only [w, ← hy, proj2_symm_chartPoint]
      rw [hwy, ← hy, coord2_symm_chartPoint]
    have hγ_deriv : HasDerivAt γ (Φ (embed2 v + (fderiv ℝ h x v) • e3 2)) 0 := by
      have hfd1 := hasFDerivAt_chartPoint (p := p₀) (Φ := Φ) (hh.differentiable (by decide) x)
      have hfd1' : HasFDerivAt (chartPoint p₀ Φ h)
          (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h x).smulRight (e3 2)))
          (x + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]; exact hfd1
      have hline : HasDerivAt (fun t : ℝ => x + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hc1 := hfd1'.comp_hasDerivAt (0 : ℝ) hline
      have hval : (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h x).smulRight (e3 2))) v =
          Φ (embed2 v + (fderiv ℝ h x v) • e3 2) := by
        simp [map_add, map_smul]
      rw [hval] at hc1
      exact hc1
    have hlhs : HasDerivAt (fun t => (Φ_q.symm (γ t - q.1)) 2)
        (inner ℝ (Φ_q (e3 2)) (Φ (embed2 v + (fderiv ℝ h x v) • e3 2))) 0 := by
      have hsub := hγ_deriv.sub_const q.1
      have hlin : HasDerivAt (fun t => (Φ_q.symm (γ t - q.1)) 2)
          ((EuclideanSpace.proj (2 : Fin 3)) (Φ_q.symm (Φ (embed2 v + (fderiv ℝ h x v) • e3 2)))) 0 :=
        ((EuclideanSpace.proj (2 : Fin 3)).comp
          Φ_q.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsub
      have hval : (EuclideanSpace.proj (2 : Fin 3))
          (Φ_q.symm (Φ (embed2 v + (fderiv ℝ h x v) • e3 2))) =
          inner ℝ (Φ_q (e3 2)) (Φ (embed2 v + (fderiv ℝ h x v) • e3 2)) := by
        change (Φ_q.symm (Φ (embed2 v + (fderiv ℝ h x v) • e3 2))) 2 = _
        rw [← inner_e3_left, ← Φ_q.inner_map_map, Φ_q.apply_symm_apply]
      rwa [hval] at hlin
    have hrhs : HasDerivAt (fun t => h_q (w t)) 0 0 := by
      have hw_deriv := (proj2.comp Φ_q.symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hγ_deriv.sub_const q.1)
      have hhq_deriv : HasFDerivAt h_q (0 : E2 →L[ℝ] ℝ) (w 0) := by
        rw [hw0, ← hdfq]
        exact (hdq.differentiable (by decide) 0).hasFDerivAt
      exact hhq_deriv.comp_hasDerivAt (0 : ℝ) hw_deriv
    exact hlhs.unique (hrhs.congr_of_eventuallyEq heq)
  set u : E3 := Φ.symm (Φ_q (e3 2))
  have hu_coord : ∀ i : Fin 2, u i.castSucc = -(u 2) * (gradH h x i) := by
    intro i
    have h' := horth (e2 i)
    rw [← Φ.symm.inner_map_map, Φ.symm_apply_apply] at h'
    change inner ℝ u (embed2 (e2 i) + fderiv ℝ h x (e2 i) • e3 2) = 0 at h'
    rw [inner_add_right, inner_smul_right, inner_e3] at h'
    have hemb : embed2 (e2 i) = e3 i.castSucc := by
      ext j; fin_cases i <;> fin_cases j <;> simp [e2_apply, e3_apply]
    rw [hemb, inner_e3] at h'
    have hgi : gradH h x i = fderiv ℝ h x (e2 i) := by
      fin_cases i <;> simp [gradH, e2_apply]
    rw [hgi]
    linarith
  have hu_eq : u = (u 2) • (e3 2 - embed2 (gradH h x)) := by
    ext j
    fin_cases j
    · simpa [e3_apply] using hu_coord 0
    · simpa [e3_apply] using hu_coord 1
    · simp [e3_apply]
  have hNq_eq : outwardNormal hK_comp hK_conv h0 hcharts q = (u 2) • chartRawNormal Φ h x := by
    change Φ_q (e3 2) = (u 2) • Φ (e3 2 - embed2 (gradH h x))
    rw [← map_smul, ← hu_eq, Φ.apply_symm_apply]
  have hnorm1 : |u 2| * ‖chartRawNormal Φ h x‖ = 1 := by
    have hn : ‖outwardNormal hK_comp hK_conv h0 hcharts q‖ = 1 :=
      norm_outwardNormal hK_comp hK_conv h0 hcharts q
    rw [hNq_eq, norm_smul, Real.norm_eq_abs] at hn
    exact hn
  have hraw_pos : 0 < ‖chartRawNormal Φ h x‖ :=
    lt_of_lt_of_le zero_lt_one (norm_chartRawNormal_ge_one Φ h x)
  have hu2_abs : |u 2| = ‖chartRawNormal Φ h x‖⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linarith)
  rcases eq_or_eq_neg_of_abs_eq hu2_abs with hu2 | hu2
  · rw [hNq_eq, hu2, chartUnitNormal]
  · exfalso
    have hneg : outwardNormal hK_comp hK_conv h0 hcharts q = -chartUnitNormal Φ h x := by
      rw [hNq_eq, hu2, neg_smul, chartUnitNormal]
    have hpos_q' : 0 < inner ℝ q.1 (outwardNormal hK_comp hK_conv h0 hcharts q) := hpos_q
    rw [hneg, inner_neg_right] at hpos_q'
    linarith

/-- Explicit local formula for `secondFF` in any `GraphChart` neighborhood. -/
lemma secondFF_chartPoint_eq {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p₀ : E3} {Φ : E3 ≃ₗᵢ[ℝ] E3} {h : E2 → ℝ}
    {U : Set E2} {V : Set E3}
    (hh : ContDiff ℝ 2 h) (hUo : IsOpen U)
    (hSV : frontier K ∩ V = chartPoint p₀ Φ h '' U)
    {x : E2} (hxU : x ∈ U)
    (hpos_x : 0 < inner ℝ (chartPoint p₀ Φ h x) (chartUnitNormal Φ h x))
    (u' v' : E3) :
    let q : frontier K := ⟨chartPoint p₀ Φ h x, by
      have hm : chartPoint p₀ Φ h x ∈ chartPoint p₀ Φ h '' U := Set.mem_image_of_mem _ hxU
      rw [← hSV] at hm; exact hm.1⟩
    secondFF hK_comp hK_conv h0 hcharts q u' v' =
      -‖chartRawNormal Φ h x‖⁻¹ *
        iteratedFDeriv ℝ 2 h x
          ![proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts q u')),
            proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts q v'))] := by
  intro q
  have hNq : outwardNormal hK_comp hK_conv h0 hcharts q = chartUnitNormal Φ h x :=
    outwardNormal_chartPoint hK_comp hK_conv h0 hcharts hh hUo hSV hxU hpos_x
  have hcq := (outwardChart_spec hK_comp hK_conv h0 hcharts q).1
  set Φ_q := outwardPhi hK_comp hK_conv h0 hcharts q
  set h_q := outwardH hK_comp hK_conv h0 hcharts q
  obtain ⟨hdq, hq0, hdfq, U_q, V_q, _, _, hVqo, hqVq, hSVq⟩ := hcq
  let Lx : E2 →L[ℝ] E3 := Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h x).smulRight (e3 2))
  have hproj_Lx : ∀ w : E3,
      projTangent hK_comp hK_conv h0 hcharts q w =
        Lx (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts q w))) := by
    intro w
    set t : E3 := projTangent hK_comp hK_conv h0 hcharts q w
    have horth_raw : inner ℝ t (chartRawNormal Φ h x) = 0 := by
      have htN : inner ℝ t (outwardNormal hK_comp hK_conv h0 hcharts q) = 0 :=
        inner_projTangent_outwardNormal hK_comp hK_conv h0 hcharts q w
      rw [hNq, chartUnitNormal, inner_smul_right] at htN
      exact (mul_eq_zero.mp htN).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr (chartRawNormal_ne_zero Φ h x)))
    have hcoord2 : (Φ.symm t) 2 = fderiv ℝ h x (proj2 (Φ.symm t)) := by
      have h1 : inner ℝ (Φ.symm t) (e3 2 - embed2 (gradH h x)) = 0 := by
        rw [← Φ.inner_map_map, Φ.apply_symm_apply]
        exact horth_raw
      rw [inner_sub_right, inner_e3] at h1
      have horth_e3 : inner ℝ (e3 2) (embed2 (gradH h x)) = 0 := by
        rw [real_inner_comm, inner_embed2_e3_two]
      have h2 : inner ℝ (Φ.symm t) (embed2 (gradH h x)) =
          inner ℝ (gradH h x) (proj2 (Φ.symm t)) := by
        nth_rw 1 [eq_embed2_add_e3_two (Φ.symm t)]
        rw [inner_add_left, inner_smul_left, horth_e3, mul_zero, add_zero,
          inner_embed2, real_inner_comm]
      rw [h2, inner_gradH] at h1
      linarith
    have ht_eq := eq_embed2_add_e3_two (Φ.symm t)
    rw [hcoord2] at ht_eq
    have hΦt := congrArg Φ ht_eq
    rw [Φ.apply_symm_apply] at hΦt
    simpa [Lx] using hΦt
  have hmain : ∀ u v : E2,
      secondFF hK_comp hK_conv h0 hcharts q (Lx u) (Lx v) =
        -‖chartRawNormal Φ h x‖⁻¹ * iteratedFDeriv ℝ 2 h x ![u, v] := by
    intro u v
    let γ : E2 → E3 := fun y => chartPoint p₀ Φ h (x + y)
    let ψ : E2 → E2 := fun y => proj2 (Φ_q.symm (γ y - q.1))
    have hγ0 : γ 0 = q.1 := by simp [γ, q]
    have hψ0 : ψ 0 = 0 := by simp [ψ, hγ0]
    have hγ_c2 : ContDiff ℝ 2 γ := by
      have h1 : γ = fun y => p₀ + Φ (embed2 (x + y) + h (x + y) • e3 2) := by
        funext y; exact chartPoint_eq_embed2 p₀ Φ h (x + y)
      rw [h1]
      have hadd : ContDiff ℝ 2 (fun y : E2 => x + y) := contDiff_const.add contDiff_id
      exact contDiff_const.add (Φ.toContinuousLinearMap.contDiff.comp
        ((embed2.contDiff.comp hadd).add ((hh.comp hadd).smul contDiff_const)))
    have hψ_c2 : ContDiff ℝ 2 ψ :=
      (proj2.comp Φ_q.symm.toContinuousLinearMap).contDiff.comp (hγ_c2.sub contDiff_const)
    have hγ_fd : HasFDerivAt γ Lx (0 : E2) := by
      have hfd := hasFDerivAt_chartPoint (p := p₀) (Φ := Φ) (hh.differentiable (by decide) x)
      have hadd : HasFDerivAt (fun y : E2 => x + y) (ContinuousLinearMap.id ℝ E2) (0 : E2) :=
        (hasFDerivAt_id (0 : E2)).const_add x
      have hfd' : HasFDerivAt (chartPoint p₀ Φ h) Lx (x + (0 : E2)) := by
        rw [add_zero]; exact hfd
      have hc1 := hfd'.comp (0 : E2) hadd
      rw [ContinuousLinearMap.comp_id] at hc1
      exact hc1
    have hψ_fd0 : HasFDerivAt ψ (proj2.comp (Φ_q.symm.toContinuousLinearMap.comp Lx)) (0 : E2) := by
      have h1 := (proj2.comp Φ_q.symm.toContinuousLinearMap).hasFDerivAt.comp (0 : E2)
        (hγ_fd.sub_const q.1)
      rw [ContinuousLinearMap.comp_assoc] at h1
      exact h1
    have hmem : ∀ᶠ y : E2 in nhds (0 : E2), γ y ∈ frontier K ∩ V_q := by
      have h1 : ∀ᶠ y : E2 in nhds (0 : E2), x + y ∈ U :=
        (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using hUo.mem_nhds hxU)
      have h2 : ∀ᶠ y : E2 in nhds (0 : E2), γ y ∈ V_q :=
        hγ_c2.continuous.continuousAt.preimage_mem_nhds (by simpa [hγ0] using hVqo.mem_nhds hqVq)
      filter_upwards [h1, h2] with y hy1 hy2
      have hfr : γ y ∈ frontier K := by
        have hm : γ y ∈ chartPoint p₀ Φ h '' U := Set.mem_image_of_mem _ hy1
        rw [← hSV] at hm; exact hm.1
      exact ⟨hfr, hy2⟩
    let rhs : E2 → ℝ := fun y => ‖chartRawNormal Φ h x‖⁻¹ * (h (x + y) - h x - fderiv ℝ h x y)
    have hev : (fun y => h_q (ψ y)) =ᶠ[nhds (0 : E2)] rhs := by
      filter_upwards [hmem] with y hy
      rw [hSVq] at hy
      obtain ⟨z, _, hz⟩ := hy
      have hψz : ψ y = z := by simp only [ψ, ← hz, proj2_symm_chartPoint]
      have hhq_eq : h_q (ψ y) = inner ℝ (γ y - q.1) (outwardNormal hK_comp hK_conv h0 hcharts q) := by
        rw [hψz, ← hz, ← coord2_symm_chartPoint (p := q.1) (Φ := Φ_q) (h := h_q) z,
          ← inner_e3, ← Φ_q.inner_map_map, Φ_q.apply_symm_apply]
        rfl
      rw [hhq_eq, hNq, chartUnitNormal, inner_smul_right]
      congr 1
      have hdiff : γ y - q.1 = Φ (embed2 y + (h (x + y) - h x) • e3 2) := by
        simp only [γ, q, chartPoint_eq_embed2]
        rw [add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        simp only [map_add, sub_smul]
        abel
      have horth_e3 : inner ℝ (e3 2) (embed2 (gradH h x)) = 0 := by
        rw [real_inner_comm, inner_embed2_e3_two]
      rw [hdiff, chartRawNormal, Φ.inner_map_map, inner_add_left, inner_sub_right, inner_sub_right,
        inner_embed2_e3_two, zero_sub, inner_embed2, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_e3, one_pow, mul_one, inner_smul_left, horth_e3,
        mul_zero, sub_zero, real_inner_comm (gradH h x) y, inner_gradH]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hfd1_ev : ∀ᶠ y : E2 in nhds (0 : E2),
        fderiv ℝ (fun z => h_q (ψ z)) y = fderiv ℝ rhs y :=
      hev.eventuallyEq_nhds.mono (fun _ hy => hy.fderiv_eq)
    have hfd1_lhs : ∀ y : E2,
        fderiv ℝ (fun z => h_q (ψ z)) y v = fderiv ℝ h_q (ψ y) (fderiv ℝ ψ y v) := by
      intro y
      have h1 : HasFDerivAt (fun z => h_q (ψ z)) ((fderiv ℝ h_q (ψ y)).comp (fderiv ℝ ψ y)) y :=
        (hdq.differentiable (by decide) (ψ y)).hasFDerivAt.comp y
          (hψ_c2.differentiable (by decide) y).hasFDerivAt
      rw [h1.fderiv]
      rfl
    have hfd1_rhs : ∀ y : E2,
        fderiv ℝ rhs y v = ‖chartRawNormal Φ h x‖⁻¹ * (fderiv ℝ h (x + y) v - fderiv ℝ h x v) := by
      intro y
      have hh_xy : HasFDerivAt (fun z => h (x + z)) (fderiv ℝ h (x + y)) y := by
        have hadd : HasFDerivAt (fun z : E2 => x + z) (ContinuousLinearMap.id ℝ E2) y :=
          (hasFDerivAt_id y).const_add x
        have h1 := (hh.differentiable (by decide) (x + y)).hasFDerivAt.comp y hadd
        rw [ContinuousLinearMap.comp_id] at h1
        exact h1
      have hsub : HasFDerivAt (fun z => h (x + z) - h x - fderiv ℝ h x z)
          (fderiv ℝ h (x + y) - fderiv ℝ h x) y :=
        (hh_xy.sub_const (h x)).sub (fderiv ℝ h x).hasFDerivAt
      have hmul : HasFDerivAt rhs
          (‖chartRawNormal Φ h x‖⁻¹ • (fderiv ℝ h (x + y) - fderiv ℝ h x)) y :=
        hsub.const_mul ‖chartRawNormal Φ h x‖⁻¹
      rw [hmul.fderiv]
      simp
    have hev_v : (fun y => fderiv ℝ h_q (ψ y) (fderiv ℝ ψ y v)) =ᶠ[nhds (0 : E2)]
        (fun y => ‖chartRawNormal Φ h x‖⁻¹ * (fderiv ℝ h (x + y) v - fderiv ℝ h x v)) := by
      filter_upwards [hfd1_ev] with y hy
      have hyv := congrArg (fun L : E2 →L[ℝ] ℝ => L v) hy
      rwa [hfd1_lhs y, hfd1_rhs y] at hyv
    have hF_fd : HasFDerivAt (fun y => fderiv ℝ h_q (ψ y))
        ((fderiv ℝ (fderiv ℝ h_q) 0).comp (fderiv ℝ ψ 0)) 0 := by
      have hdf := (hdq.fderiv_right (m := 1) (by decide)).differentiable (by decide) (ψ 0)
      have h1 := hdf.hasFDerivAt.comp (0 : E2) (hψ_c2.differentiable (by decide) 0).hasFDerivAt
      rwa [hψ0] at h1
    have hG_fd : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y v) 0 := by
      have hdf := (hψ_c2.fderiv_right (m := 1) (by decide)).differentiable (by decide) (0 : E2)
      exact (ContinuousLinearMap.apply ℝ E2 v).differentiableAt.comp (0 : E2) hdf
    have hlhs2 := hF_fd.clm_apply hG_fd.hasFDerivAt
    have hrhs2 : HasFDerivAt
        (fun y => ‖chartRawNormal Φ h x‖⁻¹ * (fderiv ℝ h (x + y) v - fderiv ℝ h x v))
        (‖chartRawNormal Φ h x‖⁻¹ • fderiv ℝ (fun z => fderiv ℝ h z v) x) 0 := by
      have hdf := (hh.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
      have h1 : DifferentiableAt ℝ (fun z => fderiv ℝ h z v) x :=
        (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp x hdf
      have h1' : HasFDerivAt (fun z => fderiv ℝ h z v) (fderiv ℝ (fun z => fderiv ℝ h z v) x) (x + (0 : E2)) := by
        rw [add_zero]; exact h1.hasFDerivAt
      have hadd : HasFDerivAt (fun y : E2 => x + y) (ContinuousLinearMap.id ℝ E2) (0 : E2) :=
        (hasFDerivAt_id (0 : E2)).const_add x
      have h2 := h1'.comp (0 : E2) hadd
      rw [ContinuousLinearMap.comp_id] at h2
      exact (h2.sub_const (fderiv ℝ h x v)).const_mul ‖chartRawNormal Φ h x‖⁻¹
    have h2eq : fderiv ℝ (fun y => fderiv ℝ h_q (ψ y) (fderiv ℝ ψ y v)) 0 =
        fderiv ℝ (fun y => ‖chartRawNormal Φ h x‖⁻¹ * (fderiv ℝ h (x + y) v - fderiv ℝ h x v)) 0 :=
      hev_v.fderiv_eq
    rw [hlhs2.fderiv, hrhs2.fderiv] at h2eq
    have happ := congrArg (fun L : E2 →L[ℝ] ℝ => L u) h2eq
    simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hψ0, hdfq, zero_apply, zero_add] at happ
    have hψ_u : fderiv ℝ ψ 0 u = proj2 (Φ_q.symm (Lx u)) := by
      rw [hψ_fd0.fderiv]; rfl
    have hψ_v : fderiv ℝ ψ 0 v = proj2 (Φ_q.symm (Lx v)) := by
      rw [hψ_fd0.fderiv]; rfl
    rw [hψ_u, hψ_v] at happ
    have hlhs_it : fderiv ℝ (fderiv ℝ h_q) 0 (proj2 (Φ_q.symm (Lx u))) (proj2 (Φ_q.symm (Lx v))) =
        iteratedFDeriv ℝ 2 h_q 0 ![proj2 (Φ_q.symm (Lx u)), proj2 (Φ_q.symm (Lx v))] := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hlhs_it, ← iteratedFDeriv_two_eq_fderiv hh x u v] at happ
    unfold secondFF
    change -iteratedFDeriv ℝ 2 h_q 0 ![proj2 (Φ_q.symm (Lx u)), proj2 (Φ_q.symm (Lx v))] = _
    rw [happ]
    ring
  conv_lhs =>
    rw [← secondFF_projTangent hK_comp hK_conv h0 hcharts q u' v',
      hproj_Lx u', hproj_Lx v', hmain]

/-- The intrinsic second fundamental form is jointly continuous on `frontier K × E3 × E3`. -/
theorem continuous_secondFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (fun puv : frontier K × E3 × E3 =>
      secondFF hK_comp hK_conv h0 hcharts puv.1 puv.2.1 puv.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, u₀, v₀⟩
  have hcp := (outwardChart_spec hK_comp hK_conv h0 hcharts p₀).1
  have hpos := (outwardChart_spec hK_comp hK_conv h0 hcharts p₀).2
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p₀
  set h := outwardH hK_comp hK_conv h0 hcharts p₀
  obtain ⟨hh, hh0, hdf, U, V, hUo, hU0, hVo, hp₀V, hSV⟩ := hcp
  let xOf : frontier K → E2 := fun q => proj2 (Φ.symm (q.1 - p₀.1))
  have hxOf_cont : Continuous xOf :=
    (proj2.comp Φ.symm.toContinuousLinearMap).continuous.comp
      (continuous_subtype_val.sub continuous_const)
  have hxOf_p₀ : xOf p₀ = 0 := by simp [xOf]
  let F : frontier K × E3 × E3 → ℝ := fun puv =>
    -‖chartRawNormal Φ h (xOf puv.1)‖⁻¹ *
      fderiv ℝ (fderiv ℝ h) (xOf puv.1)
        (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1)))
        (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.2)))
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun puv : frontier K × E3 × E3 =>
        -‖chartRawNormal Φ h (xOf puv.1)‖⁻¹) :=
      (((continuous_norm.comp ((continuous_chartRawNormal Φ hh).comp hxOf_cont)).inv₀
        (fun q => norm_ne_zero_iff.mpr (chartRawNormal_ne_zero Φ h (xOf q)))).neg).comp
        continuous_fst
    have h2 : Continuous (fun puv : frontier K × E3 × E3 =>
        fderiv ℝ (fderiv ℝ h) (xOf puv.1)) :=
      ((hh.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)).comp
        (hxOf_cont.comp continuous_fst)
    have harg0 : Continuous (fun puv : frontier K × E3 × E3 =>
        proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1))) :=
      (proj2.comp Φ.symm.toContinuousLinearMap).continuous.comp
        ((continuous_projTangent hK_comp hK_conv h0 hcharts).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have harg1 : Continuous (fun puv : frontier K × E3 × E3 =>
        proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.2))) :=
      (proj2.comp Φ.symm.toContinuousLinearMap).continuous.comp
        ((continuous_projTangent hK_comp hK_conv h0 hcharts).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have h2u : Continuous (fun puv : frontier K × E3 × E3 =>
        fderiv ℝ (fderiv ℝ h) (xOf puv.1)
          (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1)))) :=
      isBoundedBilinearMap_apply.continuous.comp (h2.prodMk harg0)
    have heval : Continuous (fun puv : frontier K × E3 × E3 =>
        fderiv ℝ (fderiv ℝ h) (xOf puv.1)
          (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1)))
          (proj2 (Φ.symm (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.2)))) :=
      isBoundedBilinearMap_apply.continuous.comp (h2u.prodMk harg1)
    exact h1.mul heval
  have hev_q : ∀ᶠ q : frontier K in nhds p₀,
      q.1 ∈ V ∧ xOf q ∈ U ∧ 0 < inner ℝ q.1 (chartUnitNormal Φ h (xOf q)) := by
    have h1 : ∀ᶠ q : frontier K in nhds p₀, q.1 ∈ V :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hp₀V)
    have h2 : ∀ᶠ q : frontier K in nhds p₀, xOf q ∈ U :=
      hxOf_cont.continuousAt.preimage_mem_nhds (by simpa [hxOf_p₀] using hUo.mem_nhds hU0)
    have h3 : ∀ᶠ q : frontier K in nhds p₀, 0 < inner ℝ q.1 (chartUnitNormal Φ h (xOf q)) := by
      have hcont_in : Continuous (fun q : frontier K => inner ℝ q.1 (chartUnitNormal Φ h (xOf q))) :=
        continuous_subtype_val.inner ((continuous_chartUnitNormal Φ hh).comp hxOf_cont)
      have hpos0 : 0 < inner ℝ p₀.1 (chartUnitNormal Φ h (xOf p₀)) := by
        rwa [hxOf_p₀, chartUnitNormal_zero Φ hdf]
      exact hcont_in.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos0)
    exact h1.and (h2.and h3)
  have hev : (fun puv : frontier K × E3 × E3 =>
      secondFF hK_comp hK_conv h0 hcharts puv.1 puv.2.1 puv.2.2) =ᶠ[nhds (p₀, u₀, v₀)] F := by
    have h1 : ∀ᶠ puv : frontier K × E3 × E3 in nhds (p₀, u₀, v₀),
        puv.1.1 ∈ V ∧ xOf puv.1 ∈ U ∧ 0 < inner ℝ puv.1.1 (chartUnitNormal Φ h (xOf puv.1)) :=
      (continuous_fst.tendsto (p₀, u₀, v₀)).eventually hev_q
    filter_upwards [h1] with puv ⟨hqV, hxU, hpos_q⟩
    have hmem : puv.1.1 ∈ frontier K ∩ V := ⟨puv.1.2, hqV⟩
    rw [hSV] at hmem
    obtain ⟨x, hxU', hxq⟩ := hmem
    have hx_eq : xOf puv.1 = x := by
      simp only [xOf, ← hxq, proj2_symm_chartPoint]
    have hpos_x : 0 < inner ℝ (chartPoint p₀.1 Φ h x) (chartUnitNormal Φ h x) := by
      rwa [hxq, ← hx_eq]
    have hq_eq : puv.1 = ⟨chartPoint p₀.1 Φ h x, by
        have hm : chartPoint p₀.1 Φ h x ∈ chartPoint p₀.1 Φ h '' U := Set.mem_image_of_mem _ hxU'
        rw [← hSV] at hm; exact hm.1⟩ := by
      ext1; exact hxq.symm
    have hform := secondFF_chartPoint_eq hK_comp hK_conv h0 hcharts hh hUo hSV hxU' hpos_x
      puv.2.1 puv.2.2
    rw [← hq_eq] at hform
    dsimp only [F]
    rw [hx_eq, hform]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hF_cont.continuousAt.congr hev.symm

/-- Half-trace (mean curvature) of `secondFF` at `p ∈ frontier K`. -/
noncomputable def halfTraceFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : ℝ :=
  (secondFF hK_comp hK_conv h0 hcharts p (e3 0) (e3 0) +
   secondFF hK_comp hK_conv h0 hcharts p (e3 1) (e3 1) +
   secondFF hK_comp hK_conv h0 hcharts p (e3 2) (e3 2)) / 2

lemma continuous_halfTraceFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (halfTraceFF hK_comp hK_conv h0 hcharts) := by
  have hc := continuous_secondFF hK_comp hK_conv h0 hcharts
  have hcomp : ∀ u v : E3,
      Continuous (fun p : frontier K => secondFF hK_comp hK_conv h0 hcharts p u v) := fun u v => by
    refine hc.comp (f := fun p : frontier K => (p, u, v)) ?_
    exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
  exact (((hcomp (e3 0) (e3 0)).add (hcomp (e3 1) (e3 1))).add (hcomp (e3 2) (e3 2))).div_const 2

/-- Trace of `secondFF` equals the sum over any orthonormal basis of the tangent plane `N(p)ᗮ`. -/
lemma secondFF_trace_eq_of_orthonormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    secondFF hK_comp hK_conv h0 hcharts p b₁ b₁ +
      secondFF hK_comp hK_conv h0 hcharts p b₂ b₂ =
    2 * halfTraceFF hK_comp hK_conv h0 hcharts p := by
  set Np := outwardNormal hK_comp hK_conv h0 hcharts p
  have hNp : ‖Np‖ = 1 := norm_outwardNormal hK_comp hK_conv h0 hcharts p
  have hb₂₁ : inner ℝ b₂ b₁ = 0 := by rw [real_inner_comm, hb₁₂]
  have hNb₁ : inner ℝ Np b₁ = 0 := by rw [real_inner_comm, hb₁N]
  have hNb₂ : inner ℝ Np b₂ = 0 := by rw [real_inner_comm, hb₂N]
  have hdecomp : ∀ w : E3, w = inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ + inner ℝ w Np • Np := by
    intro w
    set r : E3 := w - (inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ + inner ℝ w Np • Np)
    have hr1 : inner ℝ r b₁ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hb₁, one_pow, mul_one, hb₂₁, hNb₁, mul_zero, add_zero, sub_self]
    have hr2 : inner ℝ r b₂ = 0 := by
      simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hb₂, one_pow, mul_one, hb₁₂, hNb₂,
        mul_zero, zero_add, add_zero, sub_self]
    have hrN : inner ℝ r Np = 0 := by
      simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hNp, one_pow, mul_one, hb₁N, hb₂N, mul_zero, zero_add, sub_self]
    set Φ_p := outwardPhi hK_comp hK_conv h0 hcharts p
    set v₁ : E2 := proj2 (Φ_p.symm b₁)
    set v₂ : E2 := proj2 (Φ_p.symm b₂)
    set r0 : E2 := proj2 (Φ_p.symm r)
    have hb1_eq : Φ_p (embed2 v₁) = b₁ := by
      rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl b₁,
        projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₁N]
    have hb2_eq : Φ_p (embed2 v₂) = b₂ := by
      rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl b₂,
        projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₂N]
    have hr_eq : Φ_p (embed2 r0) = r := by
      rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl r,
        projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hrN]
    have hv1_norm : ‖v₁‖ = 1 := by
      rw [← norm_embed2, ← Φ_p.norm_map, hb1_eq, hb₁]
    have hv2_norm : ‖v₂‖ = 1 := by
      rw [← norm_embed2, ← Φ_p.norm_map, hb2_eq, hb₂]
    have hv12 : inner ℝ v₁ v₂ = 0 := by
      rw [← inner_embed2, ← Φ_p.inner_map_map, hb1_eq, hb2_eq, hb₁₂]
    have hr0_1 : inner ℝ r0 v₁ = 0 := by
      rw [← inner_embed2, ← Φ_p.inner_map_map, hr_eq, hb1_eq, hr1]
    have hr0_2 : inner ℝ r0 v₂ = 0 := by
      rw [← inner_embed2, ← Φ_p.inner_map_map, hr_eq, hb2_eq, hr2]
    have hr0_zero : r0 = 0 := by
      have h1 : v₁ 0 * v₁ 0 + v₁ 1 * v₁ 1 = 1 := by
        have := congrArg (· ^ 2) hv1_norm
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] at this
        simpa using this
      have h2 : v₂ 0 * v₂ 0 + v₂ 1 * v₂ 1 = 1 := by
        have := congrArg (· ^ 2) hv2_norm
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two] at this
        simpa using this
      have h12 : v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hv12
        simp only [star_trivial] at hv12
        linarith
      have hdet : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 = 1 := by nlinarith
      have h01 : r0 0 * v₁ 0 + r0 1 * v₁ 1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hr0_1
        simp only [star_trivial] at hr0_1
        linarith
      have h02 : r0 0 * v₂ 0 + r0 1 * v₂ 1 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hr0_2
        simp only [star_trivial] at hr0_2
        linarith
      have hr00 : r0 0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by linear_combination v₂ 1 * h01 - v₁ 1 * h02
      have hr01 : r0 1 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by linear_combination -v₂ 0 * h01 + v₁ 0 * h02
      have hdet_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by intro hz; rw [hz] at hdet; norm_num at hdet
      ext i
      fin_cases i
      · exact (mul_eq_zero.mp hr00).resolve_right hdet_ne
      · exact (mul_eq_zero.mp hr01).resolve_right hdet_ne
    have hr_zero : r = 0 := by rw [← hr_eq, hr0_zero, map_zero, map_zero]
    exact sub_eq_zero.mp hr_zero
  let B := secondFF hK_comp hK_conv h0 hcharts p
  have hB_exp : ∀ w : E3,
      B w w = (inner ℝ w b₁) ^ 2 * B b₁ b₁ +
        2 * (inner ℝ w b₁ * inner ℝ w b₂) * B b₁ b₂ +
        (inner ℝ w b₂) ^ 2 * B b₂ b₂ := by
    intro w
    have hw := hdecomp w
    conv_lhs => rw [hw]
    simp only [B, Np, secondFF_add_left, secondFF_add_right, secondFF_smul_left, secondFF_smul_right,
      secondFF_normal_left, secondFF_normal_right, mul_zero, add_zero]
    rw [secondFF_symm hK_comp hK_conv h0 hcharts p b₂ b₁]
    ring
  have hsum_sq : ∀ z : E3, ‖z‖ = 1 →
      (inner ℝ (e3 0) z) ^ 2 + (inner ℝ (e3 1) z) ^ 2 + (inner ℝ (e3 2) z) ^ 2 = 1 := by
    intro z hz
    simp only [inner_e3_left]
    have h1 := congrArg (· ^ 2) hz
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three] at h1
    simpa [sq] using h1
  have hsum_cross :
      inner ℝ (e3 0) b₁ * inner ℝ (e3 0) b₂ +
      inner ℝ (e3 1) b₁ * inner ℝ (e3 1) b₂ +
      inner ℝ (e3 2) b₁ * inner ℝ (e3 2) b₂ = 0 := by
    simp only [inner_e3_left]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hb₁₂
    simp only [star_trivial] at hb₁₂
    linarith
  unfold halfTraceFF
  change B b₁ b₁ + B b₂ b₂ = 2 * ((B (e3 0) (e3 0) + B (e3 1) (e3 1) + B (e3 2) (e3 2)) / 2)
  rw [hB_exp (e3 0), hB_exp (e3 1), hB_exp (e3 2)]
  have hs1 := hsum_sq b₁ hb₁
  have hs2 := hsum_sq b₂ hb₂
  linear_combination -B b₁ b₁ * hs1 - B b₂ b₂ * hs2 - 2 * B b₁ b₂ * hsum_cross

/-- Traceless second fundamental form (umbilic tensor) on `frontier K`. -/
noncomputable def tracelessFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) : ℝ :=
  secondFF hK_comp hK_conv h0 hcharts p u v -
    halfTraceFF hK_comp hK_conv h0 hcharts p *
      inner ℝ (projTangent hK_comp hK_conv h0 hcharts p u)
        (projTangent hK_comp hK_conv h0 hcharts p v)

lemma continuous_tracelessFF {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (fun puv : frontier K × E3 × E3 =>
      tracelessFF hK_comp hK_conv h0 hcharts puv.1 puv.2.1 puv.2.2) := by
  have h1 := continuous_secondFF hK_comp hK_conv h0 hcharts
  have h2 : Continuous (fun puv : frontier K × E3 × E3 =>
      halfTraceFF hK_comp hK_conv h0 hcharts puv.1) :=
    (continuous_halfTraceFF hK_comp hK_conv h0 hcharts).comp continuous_fst
  have hp1 : Continuous (fun puv : frontier K × E3 × E3 =>
      projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1) :=
    (continuous_projTangent hK_comp hK_conv h0 hcharts).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hp2 : Continuous (fun puv : frontier K × E3 × E3 =>
      projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.2) :=
    (continuous_projTangent hK_comp hK_conv h0 hcharts).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hin : Continuous (fun puv : frontier K × E3 × E3 =>
      inner ℝ (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.1)
        (projTangent hK_comp hK_conv h0 hcharts puv.1 puv.2.2)) :=
    hp1.inner hp2
  exact h1.sub (h2.mul hin)

lemma tracelessFF_symm {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v : E3) :
    tracelessFF hK_comp hK_conv h0 hcharts p u v =
      tracelessFF hK_comp hK_conv h0 hcharts p v u := by
  unfold tracelessFF
  rw [secondFF_symm, real_inner_comm]

lemma tracelessFF_add_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u₁ u₂ v : E3) :
    tracelessFF hK_comp hK_conv h0 hcharts p (u₁ + u₂) v =
      tracelessFF hK_comp hK_conv h0 hcharts p u₁ v +
      tracelessFF hK_comp hK_conv h0 hcharts p u₂ v := by
  unfold tracelessFF
  rw [secondFF_add_left, projTangent_add, inner_add_left]
  ring

lemma tracelessFF_smul_left {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (c : ℝ) (u v : E3) :
    tracelessFF hK_comp hK_conv h0 hcharts p (c • u) v =
      c * tracelessFF hK_comp hK_conv h0 hcharts p u v := by
  unfold tracelessFF
  rw [secondFF_smul_left, projTangent_smul, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

lemma tracelessFF_add_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (u v₁ v₂ : E3) :
    tracelessFF hK_comp hK_conv h0 hcharts p u (v₁ + v₂) =
      tracelessFF hK_comp hK_conv h0 hcharts p u v₁ +
      tracelessFF hK_comp hK_conv h0 hcharts p u v₂ := by
  rw [tracelessFF_symm, tracelessFF_add_left, tracelessFF_symm,
    tracelessFF_symm _ _ _ _ p v₂ u]

lemma tracelessFF_smul_right {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (c : ℝ) (u v : E3) :
    tracelessFF hK_comp hK_conv h0 hcharts p u (c • v) =
      c * tracelessFF hK_comp hK_conv h0 hcharts p u v := by
  rw [tracelessFF_symm, tracelessFF_smul_left, tracelessFF_symm]

lemma tracelessFF_trace_zero {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ +
      tracelessFF hK_comp hK_conv h0 hcharts p b₂ b₂ = 0 := by
  unfold tracelessFF
  rw [projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₁N,
    projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₂N,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb₁, hb₂, one_pow,
    mul_one]
  have htr := secondFF_trace_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
  linarith

/-- Umbilic characterization via vanishing of the traceless second fundamental form. -/
theorem isUmbilic_iff_tracelessFF_eq_zero {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    IsUmbilic (frontier K) p.1 ↔
      ∀ u v : E3, tracelessFF hK_comp hK_conv h0 hcharts p u v = 0 := by
  set Φ_p := outwardPhi hK_comp hK_conv h0 hcharts p
  set h_p := outwardH hK_comp hK_conv h0 hcharts p
  have hc_p := (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
  rw [isUmbilic_iff_of_graphChart hc_p]
  constructor
  · rintro ⟨c, hH⟩ u v
    have hsec : ∀ w₁ w₂ : E3, secondFF hK_comp hK_conv h0 hcharts p w₁ w₂ =
        -c * inner ℝ (projTangent hK_comp hK_conv h0 hcharts p w₁)
          (projTangent hK_comp hK_conv h0 hcharts p w₂) := by
      intro w₁ w₂
      unfold secondFF
      change -iteratedFDeriv ℝ 2 h_p 0 ![proj2 (Φ_p.symm w₁), proj2 (Φ_p.symm w₂)] = _
      rw [hH, ← inner_embed2, ← Φ_p.inner_map_map,
        phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl w₁,
        phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl w₂]
      ring
    have hb1 : ‖Φ_p (e3 0)‖ = 1 := by simp [norm_e3]
    have hb2 : ‖Φ_p (e3 1)‖ = 1 := by simp [norm_e3]
    have hb12 : inner ℝ (Φ_p (e3 0)) (Φ_p (e3 1)) = 0 := by
      rw [Φ_p.inner_map_map, inner_e3, e3_apply]; simp
    have hb1N : inner ℝ (Φ_p (e3 0)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
      change inner ℝ (Φ_p (e3 0)) (Φ_p (e3 2)) = 0
      rw [Φ_p.inner_map_map, inner_e3, e3_apply]; simp
    have hb2N : inner ℝ (Φ_p (e3 1)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
      change inner ℝ (Φ_p (e3 1)) (Φ_p (e3 2)) = 0
      rw [Φ_p.inner_map_map, inner_e3, e3_apply]; simp
    have htr := secondFF_trace_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb1 hb2 hb12 hb1N hb2N
    rw [hsec (Φ_p (e3 0)) (Φ_p (e3 0)), hsec (Φ_p (e3 1)) (Φ_p (e3 1)),
      projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb1N,
      projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb2N,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb1, hb2, one_pow, mul_one] at htr
    have hhalf : halfTraceFF hK_comp hK_conv h0 hcharts p = -c := by linarith
    unfold tracelessFF
    rw [hsec u v, hhalf, sub_self]
  · intro hQ
    refine ⟨-halfTraceFF hK_comp hK_conv h0 hcharts p, ?_⟩
    intro u v
    have hQ0 := hQ (Φ_p (embed2 u)) (Φ_p (embed2 v))
    unfold tracelessFF secondFF at hQ0
    have hNu : inner ℝ (Φ_p (embed2 u)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
      change inner ℝ (Φ_p (embed2 u)) (Φ_p (e3 2)) = 0
      rw [Φ_p.inner_map_map, inner_embed2_e3_two]
    have hNv : inner ℝ (Φ_p (embed2 v)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
      change inner ℝ (Φ_p (embed2 v)) (Φ_p (e3 2)) = 0
      rw [Φ_p.inner_map_map, inner_embed2_e3_two]
    rw [projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hNu,
      projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hNv,
      Φ_p.inner_map_map, inner_embed2] at hQ0
    change -iteratedFDeriv ℝ 2 h_p 0
      ![proj2 (Φ_p.symm (Φ_p (embed2 u))), proj2 (Φ_p.symm (Φ_p (embed2 v)))] -
      halfTraceFF hK_comp hK_conv h0 hcharts p * inner ℝ u v = 0 at hQ0
    rw [Φ_p.symm_apply_apply, Φ_p.symm_apply_apply, proj2_embed2, proj2_embed2] at hQ0
    linarith

/-- In any orthonormal tangent basis `(b₁, b₂)` of `N(p)ᗮ`, `p` is an umbilic iff
`tracelessFF p b₁ b₁ = 0 ∧ tracelessFF p b₁ b₂ = 0`. -/
theorem isUmbilic_iff_tracelessFF_basis {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    IsUmbilic (frontier K) p.1 ↔
      tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ = 0 ∧
      tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ = 0 := by
  rw [isUmbilic_iff_tracelessFF_eq_zero hK_comp hK_conv h0 hcharts p]
  constructor
  · intro hQ; exact ⟨hQ b₁ b₁, hQ b₁ b₂⟩
  · rintro ⟨h11, h12⟩ u v
    have h22 : tracelessFF hK_comp hK_conv h0 hcharts p b₂ b₂ = 0 := by
      have htr := tracelessFF_trace_zero hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
      linarith
    have h21 : tracelessFF hK_comp hK_conv h0 hcharts p b₂ b₁ = 0 := by
      rw [tracelessFF_symm]; exact h12
    set Np := outwardNormal hK_comp hK_conv h0 hcharts p
    have hNp : ‖Np‖ = 1 := norm_outwardNormal hK_comp hK_conv h0 hcharts p
    have hb₂₁ : inner ℝ b₂ b₁ = 0 := by rw [real_inner_comm, hb₁₂]
    have hNb₁ : inner ℝ Np b₁ = 0 := by rw [real_inner_comm, hb₁N]
    have hNb₂ : inner ℝ Np b₂ = 0 := by rw [real_inner_comm, hb₂N]
    have hproj_decomp : ∀ w : E3,
        projTangent hK_comp hK_conv h0 hcharts p w =
          inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ := by
      intro w
      set t := projTangent hK_comp hK_conv h0 hcharts p w
      set r := t - (inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂)
      have htN : inner ℝ t Np = 0 := inner_projTangent_outwardNormal hK_comp hK_conv h0 hcharts p w
      have hrN : inner ℝ r Np = 0 := by
        simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply,
          star_trivial, htN, hb₁N, hb₂N, mul_zero, add_zero, sub_zero]
      have htb1 : inner ℝ t b₁ = inner ℝ w b₁ := by
        simp only [t, projTangent, inner_sub_left, inner_smul_left, starRingEnd_apply,
          star_trivial]
        change inner ℝ w b₁ - inner ℝ w Np * inner ℝ Np b₁ = inner ℝ w b₁
        rw [hNb₁, mul_zero, sub_zero]
      have htb2 : inner ℝ t b₂ = inner ℝ w b₂ := by
        simp only [t, projTangent, inner_sub_left, inner_smul_left, starRingEnd_apply,
          star_trivial]
        change inner ℝ w b₂ - inner ℝ w Np * inner ℝ Np b₂ = inner ℝ w b₂
        rw [hNb₂, mul_zero, sub_zero]
      have hr1 : inner ℝ r b₁ = 0 := by
        simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply,
          star_trivial, htb1, real_inner_self_eq_norm_sq, hb₁, one_pow, mul_one,
          hb₂₁, mul_zero, add_zero, sub_self]
      have hr2 : inner ℝ r b₂ = 0 := by
        simp only [r, inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply,
          star_trivial, htb2, real_inner_self_eq_norm_sq, hb₂, one_pow, mul_one,
          hb₁₂, mul_zero, zero_add, sub_self]
      set Φ_p := outwardPhi hK_comp hK_conv h0 hcharts p
      set v₁ : E2 := proj2 (Φ_p.symm b₁)
      set v₂ : E2 := proj2 (Φ_p.symm b₂)
      set r0 : E2 := proj2 (Φ_p.symm r)
      have hb1_eq : Φ_p (embed2 v₁) = b₁ := by
        rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl b₁,
          projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₁N]
      have hb2_eq : Φ_p (embed2 v₂) = b₂ := by
        rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl b₂,
          projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₂N]
      have hr_eq : Φ_p (embed2 r0) = r := by
        rw [phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p rfl r,
          projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hrN]
      have hv1_norm : ‖v₁‖ = 1 := by rw [← norm_embed2, ← Φ_p.norm_map, hb1_eq, hb₁]
      have hv2_norm : ‖v₂‖ = 1 := by rw [← norm_embed2, ← Φ_p.norm_map, hb2_eq, hb₂]
      have hv12 : inner ℝ v₁ v₂ = 0 := by
        rw [← inner_embed2, ← Φ_p.inner_map_map, hb1_eq, hb2_eq, hb₁₂]
      have hr0_1 : inner ℝ r0 v₁ = 0 := by
        rw [← inner_embed2, ← Φ_p.inner_map_map, hr_eq, hb1_eq, hr1]
      have hr0_2 : inner ℝ r0 v₂ = 0 := by
        rw [← inner_embed2, ← Φ_p.inner_map_map, hr_eq, hb2_eq, hr2]
      have hr0_zero : r0 = 0 := by
        have h1 : v₁ 0 * v₁ 0 + v₁ 1 * v₁ 1 = 1 := by
          have := congrArg (· ^ 2) hv1_norm
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_two] at this
          simpa using this
        have h2 : v₂ 0 * v₂ 0 + v₂ 1 * v₂ 1 = 1 := by
          have := congrArg (· ^ 2) hv2_norm
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_two] at this
          simpa using this
        have h12' : v₁ 0 * v₂ 0 + v₁ 1 * v₂ 1 = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hv12
          simp only [star_trivial] at hv12
          linarith
        have hdet : (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) ^ 2 = 1 := by nlinarith
        have h01 : r0 0 * v₁ 0 + r0 1 * v₁ 1 = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hr0_1
          simp only [star_trivial] at hr0_1
          linarith
        have h02 : r0 0 * v₂ 0 + r0 1 * v₂ 1 = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hr0_2
          simp only [star_trivial] at hr0_2
          linarith
        have hr00 : r0 0 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
          linear_combination v₂ 1 * h01 - v₁ 1 * h02
        have hr01 : r0 1 * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
          linear_combination -v₂ 0 * h01 + v₁ 0 * h02
        have hdet_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
          intro hz; rw [hz] at hdet; norm_num at hdet
        ext i; fin_cases i
        · exact (mul_eq_zero.mp hr00).resolve_right hdet_ne
        · exact (mul_eq_zero.mp hr01).resolve_right hdet_ne
      have hr_zero : r = 0 := by rw [← hr_eq, hr0_zero, map_zero, map_zero]
      exact sub_eq_zero.mp hr_zero
    have hQ_proj : tracelessFF hK_comp hK_conv h0 hcharts p u v =
        tracelessFF hK_comp hK_conv h0 hcharts p
          (projTangent hK_comp hK_conv h0 hcharts p u)
          (projTangent hK_comp hK_conv h0 hcharts p v) := by
      unfold tracelessFF
      rw [secondFF_projTangent]
      have hpu : projTangent hK_comp hK_conv h0 hcharts p
          (projTangent hK_comp hK_conv h0 hcharts p u) =
          projTangent hK_comp hK_conv h0 hcharts p u :=
        projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p
          (inner_projTangent_outwardNormal hK_comp hK_conv h0 hcharts p u)
      have hpv : projTangent hK_comp hK_conv h0 hcharts p
          (projTangent hK_comp hK_conv h0 hcharts p v) =
          projTangent hK_comp hK_conv h0 hcharts p v :=
        projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p
          (inner_projTangent_outwardNormal hK_comp hK_conv h0 hcharts p v)
      rw [hpu, hpv]
    rw [hQ_proj, hproj_decomp u, hproj_decomp v]
    simp only [tracelessFF_add_left, tracelessFF_add_right, tracelessFF_smul_left,
      tracelessFF_smul_right, h11, h12, h21, h22, mul_zero, add_zero]

/-- The set of umbilic points on `frontier K` is closed. -/
theorem isClosed_umbilic_set {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    IsClosed {p : frontier K | IsUmbilic (frontier K) p.1} := by
  have heq : {p : frontier K | IsUmbilic (frontier K) p.1} =
      ⋂ (u : E3) (v : E3), {p : frontier K | tracelessFF hK_comp hK_conv h0 hcharts p u v = 0} := by
    ext p
    simp [isUmbilic_iff_tracelessFF_eq_zero hK_comp hK_conv h0 hcharts p]
  rw [heq]
  refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
  have hc : Continuous (fun p : frontier K => tracelessFF hK_comp hK_conv h0 hcharts p u v) := by
    refine (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp
      (f := fun p : frontier K => (p, u, v)) ?_
    exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
  exact isClosed_eq hc continuous_const

/-! ## Pillar 6: Continuous Angle Lifting, Winding Number, and Homotopy Invariance -/

/-- Normalized complex loop `f t / ‖f t‖`. -/
noncomputable def unitLoop (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  f t / (‖f t‖ : ℂ)

lemma norm_unitLoop {f : ℝ → ℂ} {t : ℝ} (hft : f t ≠ 0) : ‖unitLoop f t‖ = 1 := by
  rw [unitLoop, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hft)]

lemma continuousOn_unitLoop {f : ℝ → ℂ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hne : ∀ t ∈ s, f t ≠ 0) :
    ContinuousOn (unitLoop f) s := by
  refine hf.div (Complex.continuous_ofReal.comp_continuousOn hf.norm) ?_
  intro t ht
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))

lemma unitLoop_mul {f g : ℝ → ℂ} {t : ℝ} :
    unitLoop (fun s => f s * g s) t = unitLoop f t * unitLoop g t := by
  simp only [unitLoop, norm_mul, Complex.ofReal_mul]
  ring

lemma complex_exp_arcsin_eq {w : ℂ} (hw : ‖w‖ = 1) (hre : 0 < w.re) :
    Complex.exp ((Real.arcsin w.im : ℂ) * Complex.I) = w := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have him_lo : -1 ≤ w.im := by nlinarith
  have him_hi : w.im ≤ 1 := by nlinarith
  have hsqrt : Real.sqrt (1 - w.im ^ 2) = w.re := by
    have h1 : 1 - w.im ^ 2 = w.re ^ 2 := by linarith
    rw [h1, Real.sqrt_sq hre.le]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, hsqrt]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him_lo him_hi]

lemma exists_exp_mul_I_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = w := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) hw
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    linarith
  have him_lo : -1 ≤ w.im := by nlinarith
  have him_hi : w.im ≤ 1 := by nlinarith
  have h1 : 1 - w.im ^ 2 = w.re ^ 2 := by linarith
  by_cases hre : 0 ≤ w.re
  · refine ⟨Real.arcsin w.im, ?_⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, h1, Real.sqrt_sq hre]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arcsin him_lo him_hi]
  · push Not at hre
    refine ⟨Real.pi - Real.arcsin w.im, ?_⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_arcsin, h1,
        Real.sqrt_sq_eq_abs, abs_of_neg hre, neg_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arcsin him_lo him_hi]

lemma re_pos_of_norm_sub_lt_one {u v : ℂ} (hv : ‖v‖ = 1) (hdist : ‖u - v‖ < 1) :
    0 < (u * starRingEnd ℂ v).re := by
  have hvv : v * starRingEnd ℂ v = 1 := by
    rw [mul_comm, Complex.conj_mul', hv, Complex.ofReal_one, one_pow]
  have hsub : u * starRingEnd ℂ v - 1 = (u - v) * starRingEnd ℂ v := by
    rw [sub_mul, hvv]
  have hnorm : ‖u * starRingEnd ℂ v - 1‖ < 1 := by
    rw [hsub, norm_mul, Complex.norm_conj, hv, mul_one]
    exact hdist
  have hre : |(u * starRingEnd ℂ v - 1).re| ≤ ‖u * starRingEnd ℂ v - 1‖ :=
    Complex.abs_re_le_norm _
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith [(abs_lt.mp (lt_of_le_of_lt hre hnorm)).1]

/-- A continuous angle lift of `f` on `[0, 1]`. -/
def IsAngleLift (f : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((θ t : ℂ) * Complex.I) = unitLoop f t

/-- Every continuous nowhere-zero path on `[0, 1]` admits a continuous angle lift. -/
theorem exists_angleLift {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    ∃ θ : ℝ → ℝ, IsAngleLift f θ := by
  let u : ℝ → ℂ := unitLoop f
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := continuousOn_unitLoop hf hne
  have hu_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = 1 := fun t ht => norm_unitLoop (hne t ht)
  have hu_uc : UniformContinuousOn u (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hu_cont
  rw [Metric.uniformContinuousOn_iff] at hu_uc
  obtain ⟨δ, hδ, hδ_spec⟩ := hu_uc 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    rw [div_lt_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc (0 : ℝ) ((k : ℝ) / N)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / N), Complex.exp ((θ t : ℂ) * Complex.I) = u t := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨θ₀, hθ₀⟩ := exists_exp_mul_I_eq (hu_norm 0 (by norm_num))
      refine ⟨fun _ => θ₀, continuousOn_const, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_div, Set.mem_Icc] at ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hθ₀]
    | succ k ih =>
      intro hkN
      obtain ⟨θ_prev, hcont_prev, hexp_prev⟩ := ih (Nat.le_of_succ_le hkN)
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hN_pos.le
      have hab : a ≤ b := by
        apply div_le_div_of_nonneg_right _ hN_pos.le
        exact_mod_cast Nat.le_succ k
      have hb1 : b ≤ 1 := by
        rw [div_le_one hN_pos]
        exact_mod_cast hkN
      have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, le_trans hab hb1⟩
      let θ_right : ℝ → ℝ := fun t => θ_prev a + Real.arcsin (u t * starRingEnd ℂ (u a)).im
      let θ_new : ℝ → ℝ := fun t => if t ≤ a then θ_prev t else θ_right t
      have hθ_right_a : θ_right a = θ_prev a := by
        have hua : u a * starRingEnd ℂ (u a) = 1 := by
          rw [mul_comm, Complex.conj_mul', hu_norm a ha_mem, Complex.ofReal_one, one_pow]
        dsimp only [θ_right]
        rw [hua]
        simp
      have hθ_new_left : Set.EqOn θ_new θ_prev (Set.Icc 0 a) := fun t ht => by
        simp [θ_new, ht.2]
      have hθ_new_right : Set.EqOn θ_new θ_right (Set.Icc a b) := fun t ht => by
        dsimp [θ_new]
        split_ifs with hta
        · have heq : t = a := le_antisymm hta ht.1
          rw [heq, hθ_right_a]
        · rfl
      have hcont_right : ContinuousOn θ_right (Set.Icc a b) := by
        have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha0 hb1
        have hu_ab : ContinuousOn u (Set.Icc a b) := hu_cont.mono hsub
        exact continuousOn_const.add
          (Real.continuous_arcsin.comp_continuousOn
            (Complex.continuous_im.comp_continuousOn (hu_ab.mul continuousOn_const)))
      have hcont_new : ContinuousOn θ_new (Set.Icc 0 b) := by
        have hunion : Set.Icc 0 b = Set.Icc 0 a ∪ Set.Icc a b := (Set.Icc_union_Icc_eq_Icc ha0 hab).symm
        rw [hunion]
        intro t ht
        have hcL : ContinuousOn θ_new (Set.Icc 0 a) := hcont_prev.congr hθ_new_left
        have hcR : ContinuousOn θ_new (Set.Icc a b) := hcont_right.congr hθ_new_right
        by_cases hta : t < a
        · have hmem : Set.Icc 0 a ∈ nhdsWithin t (Set.Icc 0 a ∪ Set.Icc a b) := by
            refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hta)) ?_
            intro x hx
            rcases hx.1 with hx1 | hx2
            · exact hx1
            · exact absurd (lt_of_le_of_lt hx2.1 hx.2) (lt_irrefl a)
          exact (hcL t ⟨(Set.mem_Icc.mp (hunion ▸ ht)).1, hta.le⟩).mono_of_mem_nhdsWithin hmem
        · by_cases hat : a < t
          · have hmem : Set.Icc a b ∈ nhdsWithin t (Set.Icc 0 a ∪ Set.Icc a b) := by
              refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hat)) ?_
              intro x hx
              rcases hx.1 with hx1 | hx2
              · exact absurd (lt_of_lt_of_le hx.2 hx1.2) (lt_irrefl a)
              · exact hx2
            exact (hcR t ⟨hat.le, (Set.mem_Icc.mp (hunion ▸ ht)).2⟩).mono_of_mem_nhdsWithin hmem
          · have heq : t = a := le_antisymm (not_lt.mp hat) (not_lt.mp hta)
            rw [heq]
            exact (hcL a ⟨ha0, le_rfl⟩).union (hcR a ⟨le_rfl, hab⟩)
      refine ⟨θ_new, hcont_new, fun t ht => ?_⟩
      by_cases hta : t ≤ a
      · rw [hθ_new_left ⟨ht.1, hta⟩]
        exact hexp_prev t ⟨ht.1, hta⟩
      · push Not at hta
        rw [hθ_new_right ⟨hta.le, ht.2⟩]
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hb1⟩
        have hdist : dist t a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hta.le)]
          have hba : b - a = 1 / (N : ℝ) := by
            simp only [a, b, Nat.cast_add, Nat.cast_one]
            ring
          linarith [ht.2]
        have hnorm_sub : ‖u t - u a‖ < 1 := by
          simpa [dist_eq_norm] using hδ_spec t ht_mem a ha_mem hdist
        have hre_pos : 0 < (u t * starRingEnd ℂ (u a)).re :=
          re_pos_of_norm_sub_lt_one (hu_norm a ha_mem) hnorm_sub
        have hnorm_prod : ‖u t * starRingEnd ℂ (u a)‖ = 1 := by
          rw [norm_mul, Complex.norm_conj, hu_norm t ht_mem, hu_norm a ha_mem, mul_one]
        have hexp_a : Complex.exp ((θ_prev a : ℂ) * Complex.I) = u a :=
          hexp_prev a ⟨ha0, le_rfl⟩
        have hexp_inc : Complex.exp ((Real.arcsin (u t * starRingEnd ℂ (u a)).im : ℂ) * Complex.I) =
            u t * starRingEnd ℂ (u a) :=
          complex_exp_arcsin_eq hnorm_prod hre_pos
        dsimp [θ_right]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp_a, hexp_inc]
        have hua : u a * starRingEnd ℂ (u a) = 1 := by
          rw [mul_comm, Complex.conj_mul', hu_norm a ha_mem, Complex.ofReal_one, one_pow]
        calc
          u a * (u t * starRingEnd ℂ (u a)) = u t * (u a * starRingEnd ℂ (u a)) := by ring
          _ = u t := by rw [hua, mul_one]
  obtain ⟨θ, hcont, hexp⟩ := hind N le_rfl
  rw [div_self hN_pos.ne'] at hcont hexp
  exact ⟨θ, hcont, hexp⟩

lemma eq_const_of_continuousOn_Icc_int {d : ℝ → ℝ}
    (hd : ContinuousOn d (Set.Icc (0 : ℝ) 1))
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, d t = k) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, d t = d 0 := by
  intro t ht
  by_contra hne
  obtain ⟨k0, hk0⟩ := hint 0 (by norm_num)
  obtain ⟨kt, hkt⟩ := hint t ht
  have hk_ne : k0 ≠ kt := by intro h; apply hne; rw [hkt, hk0, h]
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hmid_mem : (k0 : ℝ) + 1 / 2 ∈ Set.Icc (d 0) (d t) := by
      rw [hk0, hkt]
      have hle : (k0 : ℝ) + 1 ≤ (kt : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      constructor <;> linarith
    have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
    obtain ⟨s, hs, hds⟩ := intermediate_value_Icc ht.1 (hd.mono hsub) hmid_mem
    obtain ⟨m, hm⟩ := hint s (hsub hs)
    have h2 : (2 * m : ℝ) = (2 * k0 + 1 : ℝ) := by linarith
    have h2z : (2 * m : ℤ) = 2 * k0 + 1 := by exact_mod_cast h2
    omega
  · have hmid_mem : (kt : ℝ) + 1 / 2 ∈ Set.Icc (d t) (d 0) := by
      rw [hk0, hkt]
      have hle : (kt : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      constructor <;> linarith
    have hsub : Set.Icc 0 t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
    obtain ⟨s, hs, hds⟩ := intermediate_value_Icc' ht.1 (hd.mono hsub) hmid_mem
    obtain ⟨m, hm⟩ := hint s (hsub hs)
    have h2 : (2 * m : ℝ) = (2 * kt + 1 : ℝ) := by linarith
    have h2z : (2 * m : ℤ) = 2 * kt + 1 := by exact_mod_cast h2
    omega

lemma exp_real_mul_I_eq_one_iff (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, add_zero, sub_zero, zero_mul] at him
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

lemma angleLift_diff_eq {f : ℝ → ℂ} {θ₁ θ₂ : ℝ → ℝ}
    (h1 : IsAngleLift f θ₁) (h2 : IsAngleLift f θ₂) :
    θ₁ 1 - θ₁ 0 = θ₂ 1 - θ₂ 0 := by
  let d : ℝ → ℝ := fun t => (θ₁ t - θ₂ t) / (2 * Real.pi)
  have hd_cont : ContinuousOn d (Set.Icc (0 : ℝ) 1) :=
    (h1.1.sub h2.1).div_const (2 * Real.pi)
  have hd_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, d t = k := by
    intro t ht
    have hexp : Complex.exp (((θ₁ t - θ₂ t : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, h1.2 t ht, h2.2 t ht,
        div_self (by intro hz; exact absurd (h1.2 t ht) (by rw [hz]; exact Complex.exp_ne_zero _))]
    obtain ⟨k, hk⟩ := (exp_real_mul_I_eq_one_iff (θ₁ t - θ₂ t)).mp hexp
    refine ⟨k, ?_⟩
    dsimp [d]
    rw [hk, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hconst := eq_const_of_continuousOn_Icc_int hd_cont hd_int 1 (by norm_num)
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  dsimp [d] at hconst
  have hsub := (div_left_inj' hpi).mp hconst
  linarith

/-- Winding number of a continuous nowhere-zero closed loop on `[0, 1]`. -/
noncomputable def windingInt (f : ℝ → ℂ) : ℤ := by
  classical
  exact if h : ∃ k : ℤ, ∀ θ : ℝ → ℝ, IsAngleLift f θ → θ 1 - θ 0 = (k : ℝ) * (2 * Real.pi)
    then h.choose else 0

lemma exists_windingInt_spec {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (hclosed : f 1 = f 0) :
    ∃ k : ℤ, ∀ θ : ℝ → ℝ, IsAngleLift f θ → θ 1 - θ 0 = (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_angleLift hf hne
  have hexp : Complex.exp (((θ₀ 1 - θ₀ 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hθ₀.2 1 (by norm_num),
      hθ₀.2 0 (by norm_num)]
    have hu1 : unitLoop f 1 = unitLoop f 0 := by simp [unitLoop, hclosed]
    rw [hu1, div_self]
    have hn := norm_unitLoop (hne 0 (by norm_num))
    intro hz; rw [hz, norm_zero] at hn; norm_num at hn
  obtain ⟨k, hk⟩ := (exp_real_mul_I_eq_one_iff (θ₀ 1 - θ₀ 0)).mp hexp
  refine ⟨k, fun θ hθ => ?_⟩
  rw [angleLift_diff_eq hθ hθ₀, hk]

lemma windingInt_spec {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (hclosed : f 1 = f 0)
    {θ : ℝ → ℝ} (hθ : IsAngleLift f θ) :
    θ 1 - θ 0 = (windingInt f : ℝ) * (2 * Real.pi) := by
  have hex := exists_windingInt_spec hf hne hclosed
  unfold windingInt
  rw [dif_pos hex]
  exact hex.choose_spec θ hθ

lemma windingInt_eq_of_lift {f : ℝ → ℂ} {θ : ℝ → ℝ} {k : ℤ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (hclosed : f 1 = f 0)
    (hθ : IsAngleLift f θ)
    (hk : θ 1 - θ 0 = (k : ℝ) * (2 * Real.pi)) :
    windingInt f = k := by
  have h1 := windingInt_spec hf hne hclosed hθ
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2 : (windingInt f : ℝ) = (k : ℝ) := mul_right_cancel₀ hpi (h1.symm.trans hk)
  exact_mod_cast h2

lemma windingInt_const {c : ℂ} (hc : c ≠ 0) :
    windingInt (fun _ => c) = 0 := by
  obtain ⟨θ₀, hθ₀⟩ := exists_exp_mul_I_eq (norm_unitLoop (f := fun _ => c) (t := 0) hc)
  refine windingInt_eq_of_lift (θ := fun _ => θ₀) continuousOn_const (fun _ _ => hc) rfl ?_ (by norm_num)
  exact ⟨continuousOn_const, fun t _ => hθ₀⟩

lemma windingInt_exp_int (k : ℤ) :
    windingInt (fun t : ℝ => Complex.exp (((k : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)) = k := by
  let f : ℝ → ℂ := fun t => Complex.exp (((k : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous f :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact hc.continuousOn
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t _ => Complex.exp_ne_zero _
  have hf_closed : f 1 = f 0 := by
    simp only [f, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (exp_real_mul_I_eq_one_iff ((k : ℝ) * (2 * Real.pi))).mpr ⟨k, rfl⟩
  have hf_norm : ∀ t : ℝ, ‖f t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hlift : IsAngleLift f (fun t => (k : ℝ) * (2 * Real.pi) * t) := by
    refine ⟨(continuous_const.mul continuous_id).continuousOn, fun t _ => ?_⟩
    simp only [unitLoop, hf_norm, Complex.ofReal_one, div_one, f]
  exact windingInt_eq_of_lift hf_cont hf_ne hf_closed hlift (by ring)

lemma windingInt_mul {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) (hf_cl : f 1 = f 0)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) (hg_cl : g 1 = g 0) :
    windingInt (fun t => f t * g t) = windingInt f + windingInt g := by
  obtain ⟨θf, hθf⟩ := exists_angleLift hf hf_ne
  obtain ⟨θg, hθg⟩ := exists_angleLift hg hg_ne
  have hfg_cont : ContinuousOn (fun t => f t * g t) (Set.Icc (0 : ℝ) 1) := hf.mul hg
  have hfg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t * g t ≠ 0 := fun t ht => mul_ne_zero (hf_ne t ht) (hg_ne t ht)
  have hfg_cl : f 1 * g 1 = f 0 * g 0 := by rw [hf_cl, hg_cl]
  have hlift : IsAngleLift (fun t => f t * g t) (fun t => θf t + θg t) := by
    refine ⟨hθf.1.add hθg.1, fun t ht => ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hθf.2 t ht, hθg.2 t ht, unitLoop_mul]
  have hwf := windingInt_spec hf hf_ne hf_cl hθf
  have hwg := windingInt_spec hg hg_ne hg_cl hθg
  refine windingInt_eq_of_lift hfg_cont hfg_ne hfg_cl hlift ?_
  push_cast
  linarith

lemma windingInt_eq_of_close {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) (hf_cl : f 1 = f 0)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) (hg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0) (hg_cl : g 1 = g 0)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖unitLoop f t - unitLoop g t‖ < 1) :
    windingInt f = windingInt g := by
  let q : ℝ → ℂ := fun t => unitLoop f t * starRingEnd ℂ (unitLoop g t)
  have hq_cont : ContinuousOn q (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_unitLoop hf hf_ne).mul
      (Complex.continuous_conj.comp_continuousOn (continuousOn_unitLoop hg hg_ne))
  have hq_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖q t‖ = 1 := fun t ht => by
    simp only [q, norm_mul, Complex.norm_conj, norm_unitLoop (hf_ne t ht), norm_unitLoop (hg_ne t ht), mul_one]
  have hq_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t ≠ 0 := fun t ht hz => by
    have := hq_norm t ht; rw [hz, norm_zero] at this; norm_num at this
  have hq_cl : q 1 = q 0 := by simp [q, unitLoop, hf_cl, hg_cl]
  have hq_lift : IsAngleLift q (fun t => Real.arcsin (q t).im) := by
    refine ⟨Real.continuous_arcsin.comp_continuousOn (Complex.continuous_im.comp_continuousOn hq_cont),
      fun t ht => ?_⟩
    have hre : 0 < (q t).re := re_pos_of_norm_sub_lt_one (norm_unitLoop (hg_ne t ht)) (hclose t ht)
    rw [complex_exp_arcsin_eq (hq_norm t ht) hre]
    simp [unitLoop, hq_norm t ht]
  have hwq : windingInt q = 0 :=
    windingInt_eq_of_lift hq_cont hq_ne hq_cl hq_lift (by simp [hq_cl])
  have hprod_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t * unitLoop g t = unitLoop f t := fun t ht => by
    dsimp [q]
    have hgg : starRingEnd ℂ (unitLoop g t) * unitLoop g t = 1 := by
      rw [Complex.conj_mul', norm_unitLoop (hg_ne t ht), Complex.ofReal_one, one_pow]
    calc
      unitLoop f t * starRingEnd ℂ (unitLoop g t) * unitLoop g t
          = unitLoop f t * (starRingEnd ℂ (unitLoop g t) * unitLoop g t) := by ring
      _ = unitLoop f t := by rw [hgg, mul_one]
  have hunit_wind : ∀ (h : ℝ → ℂ), ContinuousOn h (Set.Icc (0 : ℝ) 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≠ 0) → h 1 = h 0 →
      windingInt (unitLoop h) = windingInt h := by
    intro h hh hne hcl
    obtain ⟨θ, hθ⟩ := exists_angleLift hh hne
    have hθu : IsAngleLift (unitLoop h) θ := by
      refine ⟨hθ.1, fun t ht => ?_⟩
      rw [hθ.2 t ht]
      change unitLoop h t = unitLoop h t / (‖unitLoop h t‖ : ℂ)
      rw [norm_unitLoop (hne t ht), Complex.ofReal_one, div_one]
    have hu_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, unitLoop h t ≠ 0 := fun t ht hz => by
      have := norm_unitLoop (hne t ht); rw [hz, norm_zero] at this; norm_num at this
    exact windingInt_eq_of_lift (continuousOn_unitLoop hh hne) hu_ne (by simp [unitLoop, hcl])
      hθu (windingInt_spec hh hne hcl hθ)
  have hq_mul : windingInt (fun t => q t * unitLoop g t) = windingInt q + windingInt (unitLoop g) :=
    windingInt_mul hq_cont hq_ne hq_cl (continuousOn_unitLoop hg hg_ne)
      (fun t ht hz => by have := norm_unitLoop (hg_ne t ht); rw [hz, norm_zero] at this; norm_num at this)
      (by simp [unitLoop, hg_cl])
  have hsame : windingInt (fun t => q t * unitLoop g t) = windingInt (unitLoop f) := by
    obtain ⟨θ, hθ⟩ := exists_angleLift (continuousOn_unitLoop hf hf_ne)
      (fun t ht hz => by have := norm_unitLoop (hf_ne t ht); rw [hz, norm_zero] at this; norm_num at this)
    have hθ' : IsAngleLift (fun t => q t * unitLoop g t) θ := by
      refine ⟨hθ.1, fun t ht => ?_⟩
      rw [hθ.2 t ht]
      change unitLoop f t / (‖unitLoop f t‖ : ℂ) =
        (q t * unitLoop g t) / (‖q t * unitLoop g t‖ : ℂ)
      rw [hprod_eq t ht]
    have hqg_cont : ContinuousOn (fun t => q t * unitLoop g t) (Set.Icc (0 : ℝ) 1) :=
      hq_cont.mul (continuousOn_unitLoop hg hg_ne)
    have hqg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, q t * unitLoop g t ≠ 0 := fun t ht => by
      rw [hprod_eq t ht]
      intro hz; have := norm_unitLoop (hf_ne t ht); rw [hz, norm_zero] at this; norm_num at this
    have hqg_cl : q 1 * unitLoop g 1 = q 0 * unitLoop g 0 := by rw [hq_cl, unitLoop, unitLoop, hg_cl]
    exact windingInt_eq_of_lift hqg_cont hqg_ne hqg_cl hθ'
      (windingInt_spec (continuousOn_unitLoop hf hf_ne)
        (fun t ht hz => by have := norm_unitLoop (hf_ne t ht); rw [hz, norm_zero] at this; norm_num at this)
        (by simp [unitLoop, hf_cl]) hθ)
  rw [← hunit_wind f hf hf_ne hf_cl, ← hunit_wind g hg hg_ne hg_cl, ← hsame, hq_mul, hwq, zero_add]

/-- Homotopy invariance of `windingInt` for closed nowhere-zero loops on `[0, 1]`. -/
theorem windingInt_homotopic {H : ℝ × ℝ → ℂ}
    (hH : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0)
    (hclosed : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0)) :
    windingInt (fun t => H (0, t)) = windingInt (fun t => H (1, t)) := by
  let U : ℝ × ℝ → ℂ := fun st => H st / (‖H st‖ : ℂ)
  have hU_cont : ContinuousOn U (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine hH.div (Complex.continuous_ofReal.comp_continuousOn hH.norm) ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne s hs t ht))
  have hU_uc : UniformContinuousOn U (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hU_cont
  rw [Metric.uniformContinuousOn_iff] at hU_uc
  obtain ⟨δ, hδ, hδ_spec⟩ := hU_uc 1 zero_lt_one
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := lt_trans hM (by exact_mod_cast Nat.lt_succ_self M)
    rw [div_lt_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith
  have hslice_cont : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun t => H (s, t)) (Set.Icc (0 : ℝ) 1) :=
    fun s hs => hH.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hs, ht⟩)
  have hind : ∀ k : ℕ, k ≤ N →
      windingInt (fun t => H (0, t)) = windingInt (fun t => H ((k : ℝ) / N, t)) := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ k ih =>
      intro hkN
      rw [ih (Nat.le_of_succ_le hkN)]
      set s₁ : ℝ := (k : ℝ) / N
      set s₂ : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hkN)⟩
      have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le,
        (div_le_one hN_pos).mpr (by exact_mod_cast hkN)⟩
      refine windingInt_eq_of_close (hslice_cont s₁ hs₁) (hne s₁ hs₁) (hclosed s₁ hs₁)
        (hslice_cont s₂ hs₂) (hne s₂ hs₂) (hclosed s₂ hs₂) ?_
      intro t ht
      have hd : dist (s₁, t) (s₂, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Real.dist_eq]
        have hdiff : s₁ - s₂ = -(1 / (N : ℝ)) := by
          simp only [s₁, s₂, Nat.cast_add, Nat.cast_one]; ring
        rw [hdiff, abs_neg, abs_of_pos (div_pos one_pos hN_pos)]
        exact hstep
      simpa [U, unitLoop, dist_eq_norm] using hδ_spec (s₁, t) ⟨hs₁, ht⟩ (s₂, t) ⟨hs₂, ht⟩ hd
  have hfinal := hind N le_rfl
  rwa [div_self hN_pos.ne'] at hfinal

/-- If a continuous nowhere-zero map on the closed unit disk `‖x‖ ≤ 1` restricts to the boundary
circle `t ↦ (cos (2πt), sin (2πt))`, its winding number is `0`. -/
theorem windingInt_eq_zero_of_disk {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F {xy : ℝ × ℝ | xy.1 ^ 2 + xy.2 ^ 2 ≤ 1})
    (hne : ∀ xy, xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 → F xy ≠ 0) :
    windingInt (fun t => F (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = 0 := by
  let H : ℝ × ℝ → ℂ := fun st =>
    F (st.1 * Real.cos (2 * Real.pi * st.2), st.1 * Real.sin (2 * Real.pi * st.2))
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t : ℝ,
      (s * Real.cos (2 * Real.pi * t)) ^ 2 + (s * Real.sin (2 * Real.pi * t)) ^ 2 ≤ 1 := by
    intro s hs t
    have hcs : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : Continuous (fun st : ℝ × ℝ =>
        (st.1 * Real.cos (2 * Real.pi * st.2), st.1 * Real.sin (2 * Real.pi * st.2))) :=
      (continuous_fst.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
    exact hF.comp hmap.continuousOn (fun st hst => hmem st.1 hst.1 st.2)
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0 :=
    fun s hs t _ => hne _ (hmem s hs t)
  have hH_cl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
    intro s _
    simp [H, Real.cos_two_pi, Real.sin_two_pi]
  have hhom := windingInt_homotopic hH_cont hH_ne hH_cl
  have h0 : (fun t => H (0, t)) = fun _ => F (0, 0) := by funext t; simp [H]
  have h1 : (fun t => H (1, t)) = fun t => F (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
    funext t; simp [H]
  rw [h0, h1] at hhom
  rw [← hhom, windingInt_const (hne (0, 0) (by norm_num))]

/-! ### Pillar 7: Frame transport, stereographic Hopf differential, existence of an umbilic, and sole-umbilic index -/

/-- Construct a vector in `E3` from three real coordinates. -/
noncomputable def vec3 (a b c : ℝ) : E3 :=
  a • e3 0 + b • e3 1 + c • e3 2

@[simp] lemma vec3_apply_zero (a b c : ℝ) : vec3 a b c 0 = a := by
  simp [vec3, e3_apply]

@[simp] lemma vec3_apply_one (a b c : ℝ) : vec3 a b c 1 = b := by
  simp [vec3, e3_apply]

@[simp] lemma vec3_apply_two (a b c : ℝ) : vec3 a b c 2 = c := by
  simp [vec3, e3_apply]

lemma inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (vec3 a₁ b₁ c₁) (vec3 a₂ b₂ c₂) = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

lemma norm_vec3_eq_one {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖vec3 a b c‖ = 1 := by
  have hsq : ‖vec3 a b c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec3]
    linarith
  nlinarith [norm_nonneg (vec3 a b c)]

lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {fa fb fc : X → ℝ}
    (ha : Continuous fa) (hb : Continuous fb) (hc : Continuous fc) :
    Continuous (fun x => vec3 (fa x) (fb x) (fc x)) :=
  ((ha.smul continuous_const).add (hb.smul continuous_const)).add (hc.smul continuous_const)

/-- Minimal-rotation transport of a vector in `uᗮ` into `nᗮ`, singularity-free whenever `1 + ⟪u, n⟫ > 0`. -/
noncomputable def frameTransport (u n v : E3) : E3 :=
  v - (inner ℝ v n / (1 + inner ℝ u n)) • (u + n)

lemma frameTransport_add (u n v₁ v₂ : E3) :
    frameTransport u n (v₁ + v₂) = frameTransport u n v₁ + frameTransport u n v₂ := by
  simp only [frameTransport, inner_add_left, add_div, add_smul]
  abel

lemma frameTransport_smul (u n : E3) (c : ℝ) (v : E3) :
    frameTransport u n (c • v) = c • frameTransport u n v := by
  simp only [frameTransport, inner_smul_left, starRingEnd_apply, star_trivial, mul_div_assoc,
    smul_sub, smul_smul]

lemma inner_frameTransport_right {u n v : E3} (hn : ‖n‖ = 1) (hpos : 0 < 1 + inner ℝ u n) :
    inner ℝ (frameTransport u n v) n = 0 := by
  unfold frameTransport
  rw [inner_sub_left, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hn, one_pow]
  simp only [starRingEnd_apply, star_trivial]
  have hne : 1 + inner ℝ u n ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

lemma inner_frameTransport {u n v w : E3} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hpos : 0 < 1 + inner ℝ u n) (hvu : inner ℝ v u = 0) (hwu : inner ℝ w u = 0) :
    inner ℝ (frameTransport u n v) (frameTransport u n w) = inner ℝ v w := by
  unfold frameTransport
  have huv : inner ℝ u v = 0 := by rw [real_inner_comm, hvu]
  have huw : inner ℝ u w = 0 := by rw [real_inner_comm, hwu]
  have hnu : inner ℝ n u = inner ℝ u n := real_inner_comm _ _
  have hnv : inner ℝ n v = inner ℝ v n := real_inner_comm _ _
  have hnw : inner ℝ n w = inner ℝ w n := real_inner_comm _ _
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hn, one_pow,
    hvu, huw, hnu, hnw]
  simp only [starRingEnd_apply, star_trivial, zero_add]
  have hne : 1 + inner ℝ u n ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

lemma norm_frameTransport {u n v : E3} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (hpos : 0 < 1 + inner ℝ u n) (hvu : inner ℝ v u = 0) :
    ‖frameTransport u n v‖ = ‖v‖ := by
  have hsq : ‖frameTransport u n v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_frameTransport hu hn hpos hvu hvu]
  nlinarith [norm_nonneg (frameTransport u n v), norm_nonneg v]

/-- Stereographic parameterization of the southern hemisphere (on the unit disk). -/
noncomputable def stereoSouth (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 (2 * xy.1 / d) (2 * xy.2 / d) ((xy.1 ^ 2 + xy.2 ^ 2 - 1) / d)

noncomputable def stereoSouthE1 (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 ((1 - xy.1 ^ 2 + xy.2 ^ 2) / d) ((-2 * xy.1 * xy.2) / d) ((2 * xy.1) / d)

noncomputable def stereoSouthE2 (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 ((2 * xy.1 * xy.2) / d) (-(1 + xy.1 ^ 2 - xy.2 ^ 2) / d) ((-2 * xy.2) / d)

/-- Stereographic parameterization of the northern hemisphere (on the unit disk). -/
noncomputable def stereoNorth (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 (2 * xy.1 / d) (2 * xy.2 / d) ((1 - xy.1 ^ 2 - xy.2 ^ 2) / d)

noncomputable def stereoNorthE1 (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 ((1 - xy.1 ^ 2 + xy.2 ^ 2) / d) ((-2 * xy.1 * xy.2) / d) ((-2 * xy.1) / d)

noncomputable def stereoNorthE2 (xy : ℝ × ℝ) : E3 :=
  let d := 1 + xy.1 ^ 2 + xy.2 ^ 2
  vec3 ((-2 * xy.1 * xy.2) / d) ((1 + xy.1 ^ 2 - xy.2 ^ 2) / d) ((-2 * xy.2) / d)

lemma stereo_denom_pos (xy : ℝ × ℝ) : 0 < 1 + xy.1 ^ 2 + xy.2 ^ 2 := by
  nlinarith [sq_nonneg xy.1, sq_nonneg xy.2]

lemma norm_stereoSouth (xy : ℝ × ℝ) : ‖stereoSouth xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma norm_stereoSouthE1 (xy : ℝ × ℝ) : ‖stereoSouthE1 xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma norm_stereoSouthE2 (xy : ℝ × ℝ) : ‖stereoSouthE2 xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoSouthE1_E2 (xy : ℝ × ℝ) :
    inner ℝ (stereoSouthE1 xy) (stereoSouthE2 xy) = 0 := by
  unfold stereoSouthE1 stereoSouthE2
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoSouthE1_pos (xy : ℝ × ℝ) :
    inner ℝ (stereoSouthE1 xy) (stereoSouth xy) = 0 := by
  unfold stereoSouthE1 stereoSouth
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoSouthE2_pos (xy : ℝ × ℝ) :
    inner ℝ (stereoSouthE2 xy) (stereoSouth xy) = 0 := by
  unfold stereoSouthE2 stereoSouth
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma norm_stereoNorth (xy : ℝ × ℝ) : ‖stereoNorth xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma norm_stereoNorthE1 (xy : ℝ × ℝ) : ‖stereoNorthE1 xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma norm_stereoNorthE2 (xy : ℝ × ℝ) : ‖stereoNorthE2 xy‖ = 1 := by
  apply norm_vec3_eq_one
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoNorthE1_E2 (xy : ℝ × ℝ) :
    inner ℝ (stereoNorthE1 xy) (stereoNorthE2 xy) = 0 := by
  unfold stereoNorthE1 stereoNorthE2
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoNorthE1_pos (xy : ℝ × ℝ) :
    inner ℝ (stereoNorthE1 xy) (stereoNorth xy) = 0 := by
  unfold stereoNorthE1 stereoNorth
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma inner_stereoNorthE2_pos (xy : ℝ × ℝ) :
    inner ℝ (stereoNorthE2 xy) (stereoNorth xy) = 0 := by
  unfold stereoNorthE2 stereoNorth
  rw [inner_vec3]
  have hd : 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := (stereo_denom_pos xy).ne'
  field_simp [hd]
  ring

lemma continuous_stereoSouth : Continuous stereoSouth := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    ((continuous_const.mul continuous_fst).div hd hne)
    ((continuous_const.mul continuous_snd).div hd hne)
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub continuous_const).div hd hne)

lemma continuous_stereoSouthE1 : Continuous stereoSouthE1 := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    (((continuous_const.sub (continuous_fst.pow 2)).add (continuous_snd.pow 2)).div hd hne)
    (((continuous_const.mul continuous_fst).mul continuous_snd).div hd hne)
    ((continuous_const.mul continuous_fst).div hd hne)

lemma continuous_stereoSouthE2 : Continuous stereoSouthE2 := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    (((continuous_const.mul continuous_fst).mul continuous_snd).div hd hne)
    ((((continuous_const.add (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).neg).div hd hne)
    ((continuous_const.mul continuous_snd).div hd hne)

lemma continuous_stereoNorth : Continuous stereoNorth := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    ((continuous_const.mul continuous_fst).div hd hne)
    ((continuous_const.mul continuous_snd).div hd hne)
    (((continuous_const.sub (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).div hd hne)

lemma continuous_stereoNorthE1 : Continuous stereoNorthE1 := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    (((continuous_const.sub (continuous_fst.pow 2)).add (continuous_snd.pow 2)).div hd hne)
    (((continuous_const.mul continuous_fst).mul continuous_snd).div hd hne)
    ((continuous_const.mul continuous_fst).div hd hne)

lemma continuous_stereoNorthE2 : Continuous stereoNorthE2 := by
  have hd : Continuous (fun xy : ℝ × ℝ => 1 + xy.1 ^ 2 + xy.2 ^ 2) :=
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2)
  have hne : ∀ xy : ℝ × ℝ, 1 + xy.1 ^ 2 + xy.2 ^ 2 ≠ 0 := fun xy => (stereo_denom_pos xy).ne'
  exact continuous_vec3
    (((continuous_const.mul continuous_fst).mul continuous_snd).div hd hne)
    (((continuous_const.add (continuous_fst.pow 2)).sub (continuous_snd.pow 2)).div hd hne)
    ((continuous_const.mul continuous_snd).div hd hne)

lemma stereoSouth_eq_stereoNorth_circle (θ : ℝ) :
    stereoSouth (Real.cos θ, Real.sin θ) = stereoNorth (Real.cos θ, Real.sin θ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h0 : 1 - Real.cos θ ^ 2 - Real.sin θ ^ 2 = 0 := by linarith
  ext i
  fin_cases i <;> simp [stereoSouth, stereoNorth, vec3, e3_apply, h0]

lemma stereoSouthE1_circle_eq (θ : ℝ) :
    stereoSouthE1 (Real.cos θ, Real.sin θ) =
      Real.cos (Real.pi + 2 * θ) • stereoNorthE1 (Real.cos θ, Real.sin θ) +
        Real.sin (Real.pi + 2 * θ) • stereoNorthE2 (Real.cos θ, Real.sin θ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hd : 1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 = 2 := by linarith
  have hcos : Real.cos (Real.pi + 2 * θ) = -(Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    rw [add_comm, Real.cos_add_pi, Real.cos_two_mul']
  have hsin : Real.sin (Real.pi + 2 * θ) = -(2 * Real.sin θ * Real.cos θ) := by
    rw [add_comm, Real.sin_add_pi, Real.sin_two_mul]
  ext i
  fin_cases i
  · simp [stereoSouthE1, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    linear_combination -(1 + Real.cos θ ^ 2 + Real.sin θ ^ 2) / 2 * hcs
  · simp [stereoSouthE1, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    ring
  · simp [stereoSouthE1, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    linear_combination -Real.cos θ * hcs

lemma stereoSouthE2_circle_eq (θ : ℝ) :
    stereoSouthE2 (Real.cos θ, Real.sin θ) =
      (-Real.sin (Real.pi + 2 * θ)) • stereoNorthE1 (Real.cos θ, Real.sin θ) +
        Real.cos (Real.pi + 2 * θ) • stereoNorthE2 (Real.cos θ, Real.sin θ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hd : 1 + Real.cos θ ^ 2 + Real.sin θ ^ 2 = 2 := by linarith
  have hcos : Real.cos (Real.pi + 2 * θ) = -(Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    rw [add_comm, Real.cos_add_pi, Real.cos_two_mul']
  have hsin : Real.sin (Real.pi + 2 * θ) = -(2 * Real.sin θ * Real.cos θ) := by
    rw [add_comm, Real.sin_add_pi, Real.sin_two_mul]
  ext i
  fin_cases i
  · simp [stereoSouthE2, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    ring
  · simp [stereoSouthE2, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    linear_combination (1 + Real.cos θ ^ 2 + Real.sin θ ^ 2) / 2 * hcs
  · simp [stereoSouthE2, stereoNorthE1, stereoNorthE2, vec3, e3_apply, hd, hcos, hsin]
    linear_combination Real.sin θ * hcs

/-- Complexified traceless second fundamental form (Hopf differential) in a tangent frame `(b₁, b₂)`. -/
noncomputable def hopfComplex {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) (b₁ b₂ : E3) : ℂ :=
  (tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ : ℂ) -
    (tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ : ℂ) * Complex.I

lemma hopfComplex_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    hopfComplex hK_comp hK_conv h0 hcharts p b₁ b₂ = 0 ↔ IsUmbilic (frontier K) p.1 := by
  rw [isUmbilic_iff_tracelessFF_basis hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N]
  unfold hopfComplex
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, mul_zero, mul_one, sub_zero, zero_sub,
      add_zero] at hre him
    exact ⟨hre, by linarith⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

lemma hopfComplex_rotate {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (α : ℝ) :
    hopfComplex hK_comp hK_conv h0 hcharts p
        (Real.cos α • b₁ + Real.sin α • b₂)
        ((-Real.sin α) • b₁ + Real.cos α • b₂) =
      Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) *
        hopfComplex hK_comp hK_conv h0 hcharts p b₁ b₂ := by
  have h22 : tracelessFF hK_comp hK_conv h0 hcharts p b₂ b₂ =
      -tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ := by
    have htr := tracelessFF_trace_zero hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
    linarith
  have h21 : tracelessFF hK_comp hK_conv h0 hcharts p b₂ b₁ =
      tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ :=
    tracelessFF_symm hK_comp hK_conv h0 hcharts p b₂ b₁
  have hQ11 : tracelessFF hK_comp hK_conv h0 hcharts p
      (Real.cos α • b₁ + Real.sin α • b₂) (Real.cos α • b₁ + Real.sin α • b₂) =
      Real.cos (2 * α) * tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ +
        Real.sin (2 * α) * tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ := by
    simp only [tracelessFF_add_left, tracelessFF_add_right, tracelessFF_smul_left,
      tracelessFF_smul_right]
    rw [h22, h21, Real.cos_two_mul', Real.sin_two_mul]
    ring
  have hQ12 : tracelessFF hK_comp hK_conv h0 hcharts p
      (Real.cos α • b₁ + Real.sin α • b₂) ((-Real.sin α) • b₁ + Real.cos α • b₂) =
      -Real.sin (2 * α) * tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ +
        Real.cos (2 * α) * tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ := by
    simp only [tracelessFF_add_left, tracelessFF_add_right, tracelessFF_smul_left,
      tracelessFF_smul_right]
    rw [h22, h21, Real.cos_two_mul', Real.sin_two_mul]
    ring
  apply Complex.ext
  · unfold hopfComplex
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    rw [hQ11]
    ring
  · unfold hopfComplex
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    rw [hQ12]
    ring

/-- Point on `frontier K` corresponding to unit vector `u` rotated by `Ψ`. -/
noncomputable def sphereToFrontier {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (u : E3) (hu : ‖u‖ = 1) : frontier K :=
  (radialHomeo hK_comp hK_conv h0).symm ⟨Ψ u, by simp [hu]⟩

lemma inner_pos_sphereToFrontier {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) {u : E3} (hu : ‖u‖ = 1) :
    0 < 1 + inner ℝ (Ψ u)
      (outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ u hu)) := by
  set p := sphereToFrontier hK_comp hK_conv h0 Ψ u hu
  have hp_eq : p.1 = radialScale K (Ψ u) • Ψ u :=
    radialHomeo_symm_apply hK_comp hK_conv h0 ⟨Ψ u, by simp [hu]⟩
  have hΨu_ne : Ψ u ≠ 0 := by
    intro h
    have h1 : ‖Ψ u‖ = 1 := by simp [hu]
    rw [h, norm_zero] at h1
    norm_num at h1
  have hr_pos : 0 < radialScale K (Ψ u) := radialScale_pos hK_comp h0 hΨu_ne
  have hin_pos : 0 < inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) :=
    inner_pos_outwardNormal hK_comp hK_conv h0 hcharts p
  rw [hp_eq, inner_smul_left] at hin_pos
  simp only [starRingEnd_apply, star_trivial] at hin_pos
  have huN_pos : 0 < inner ℝ (Ψ u) (outwardNormal hK_comp hK_conv h0 hcharts p) :=
    pos_of_mul_pos_right hin_pos hr_pos.le
  linarith

/-- Hopf differential pulled back to the southern stereographic chart rotated by `Ψ`. -/
noncomputable def hopfSouth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) : ℂ :=
  let u := Ψ (stereoSouth xy)
  let p := sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)
  let n := outwardNormal hK_comp hK_conv h0 hcharts p
  hopfComplex hK_comp hK_conv h0 hcharts p
    (frameTransport u n (Ψ (stereoSouthE1 xy)))
    (frameTransport u n (Ψ (stereoSouthE2 xy)))

/-- Hopf differential pulled back to the northern stereographic chart rotated by `Ψ`. -/
noncomputable def hopfNorth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) : ℂ :=
  let u := Ψ (stereoNorth xy)
  let p := sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)
  let n := outwardNormal hK_comp hK_conv h0 hcharts p
  hopfComplex hK_comp hK_conv h0 hcharts p
    (frameTransport u n (Ψ (stereoNorthE1 xy)))
    (frameTransport u n (Ψ (stereoNorthE2 xy)))

lemma continuous_hopfSouth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (hopfSouth hK_comp hK_conv h0 hcharts Ψ) := by
  unfold hopfSouth hopfComplex
  dsimp only
  have hu : Continuous (fun xy : ℝ × ℝ => Ψ (stereoSouth xy)) :=
    Ψ.continuous.comp continuous_stereoSouth
  have hp : Continuous (fun xy : ℝ × ℝ =>
      sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)) :=
    (radialHomeo hK_comp hK_conv h0).symm.continuous.comp (hu.subtype_mk _)
  have hn : Continuous (fun xy : ℝ × ℝ =>
      outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy))) :=
    (continuous_outwardNormal hK_comp hK_conv h0 hcharts).comp hp
  have hdenom : Continuous (fun xy : ℝ × ℝ =>
      1 + inner ℝ (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))) :=
    continuous_const.add (hu.inner hn)
  have hdenom_ne : ∀ xy : ℝ × ℝ,
      1 + inner ℝ (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy))) ≠ 0 :=
    fun xy => (inner_pos_sphereToFrontier hK_comp hK_conv h0 hcharts Ψ (norm_stereoSouth xy)).ne'
  have hb1 : Continuous (fun xy : ℝ × ℝ =>
      frameTransport (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
        (Ψ (stereoSouthE1 xy))) := by
    unfold frameTransport
    have hv : Continuous (fun xy : ℝ × ℝ => Ψ (stereoSouthE1 xy)) :=
      Ψ.continuous.comp continuous_stereoSouthE1
    exact hv.sub (((hv.inner hn).div hdenom hdenom_ne).smul (hu.add hn))
  have hb2 : Continuous (fun xy : ℝ × ℝ =>
      frameTransport (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
        (Ψ (stereoSouthE2 xy))) := by
    unfold frameTransport
    have hv : Continuous (fun xy : ℝ × ℝ => Ψ (stereoSouthE2 xy)) :=
      Ψ.continuous.comp continuous_stereoSouthE2
    exact hv.sub (((hv.inner hn).div hdenom hdenom_ne).smul (hu.add hn))
  have h11 := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp.prodMk (hb1.prodMk hb1))
  have h12 := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp.prodMk (hb1.prodMk hb2))
  exact (Complex.continuous_ofReal.comp h11).sub
    ((Complex.continuous_ofReal.comp h12).mul continuous_const)

lemma continuous_hopfNorth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (hopfNorth hK_comp hK_conv h0 hcharts Ψ) := by
  unfold hopfNorth hopfComplex
  dsimp only
  have hu : Continuous (fun xy : ℝ × ℝ => Ψ (stereoNorth xy)) :=
    Ψ.continuous.comp continuous_stereoNorth
  have hp : Continuous (fun xy : ℝ × ℝ =>
      sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)) :=
    (radialHomeo hK_comp hK_conv h0).symm.continuous.comp (hu.subtype_mk _)
  have hn : Continuous (fun xy : ℝ × ℝ =>
      outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy))) :=
    (continuous_outwardNormal hK_comp hK_conv h0 hcharts).comp hp
  have hdenom : Continuous (fun xy : ℝ × ℝ =>
      1 + inner ℝ (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))) :=
    continuous_const.add (hu.inner hn)
  have hdenom_ne : ∀ xy : ℝ × ℝ,
      1 + inner ℝ (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy))) ≠ 0 :=
    fun xy => (inner_pos_sphereToFrontier hK_comp hK_conv h0 hcharts Ψ (norm_stereoNorth xy)).ne'
  have hb1 : Continuous (fun xy : ℝ × ℝ =>
      frameTransport (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
        (Ψ (stereoNorthE1 xy))) := by
    unfold frameTransport
    have hv : Continuous (fun xy : ℝ × ℝ => Ψ (stereoNorthE1 xy)) :=
      Ψ.continuous.comp continuous_stereoNorthE1
    exact hv.sub (((hv.inner hn).div hdenom hdenom_ne).smul (hu.add hn))
  have hb2 : Continuous (fun xy : ℝ × ℝ =>
      frameTransport (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
        (Ψ (stereoNorthE2 xy))) := by
    unfold frameTransport
    have hv : Continuous (fun xy : ℝ × ℝ => Ψ (stereoNorthE2 xy)) :=
      Ψ.continuous.comp continuous_stereoNorthE2
    exact hv.sub (((hv.inner hn).div hdenom hdenom_ne).smul (hu.add hn))
  have h11 := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp.prodMk (hb1.prodMk hb1))
  have h12 := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp.prodMk (hb1.prodMk hb2))
  exact (Complex.continuous_ofReal.comp h11).sub
    ((Complex.continuous_ofReal.comp h12).mul continuous_const)

lemma hopfSouth_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) :
    hopfSouth hK_comp hK_conv h0 hcharts Ψ xy = 0 ↔
      IsUmbilic (frontier K)
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)).1 := by
  have hu : ‖Ψ (stereoSouth xy)‖ = 1 := by simp [norm_stereoSouth]
  have hn : ‖outwardNormal hK_comp hK_conv h0 hcharts
      (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy))‖ = 1 :=
    norm_outwardNormal _ _ _ _ _
  have hpos := inner_pos_sphereToFrontier hK_comp hK_conv h0 hcharts Ψ (norm_stereoSouth xy)
  have he1u : inner ℝ (Ψ (stereoSouthE1 xy)) (Ψ (stereoSouth xy)) = 0 := by
    rw [Ψ.inner_map_map, inner_stereoSouthE1_pos]
  have he2u : inner ℝ (Ψ (stereoSouthE2 xy)) (Ψ (stereoSouth xy)) = 0 := by
    rw [Ψ.inner_map_map, inner_stereoSouthE2_pos]
  have hb1 : ‖frameTransport (Ψ (stereoSouth xy))
      (outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
      (Ψ (stereoSouthE1 xy))‖ = 1 := by
    rw [norm_frameTransport hu hn hpos he1u, Ψ.norm_map, norm_stereoSouthE1]
  have hb2 : ‖frameTransport (Ψ (stereoSouth xy))
      (outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
      (Ψ (stereoSouthE2 xy))‖ = 1 := by
    rw [norm_frameTransport hu hn hpos he2u, Ψ.norm_map, norm_stereoSouthE2]
  have hb12 : inner ℝ
      (frameTransport (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
        (Ψ (stereoSouthE1 xy)))
      (frameTransport (Ψ (stereoSouth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)))
        (Ψ (stereoSouthE2 xy))) = 0 := by
    rw [inner_frameTransport hu hn hpos he1u he2u, Ψ.inner_map_map, inner_stereoSouthE1_E2]
  have hb1N := inner_frameTransport_right (u := Ψ (stereoSouth xy))
    (v := Ψ (stereoSouthE1 xy)) hn hpos
  have hb2N := inner_frameTransport_right (u := Ψ (stereoSouth xy))
    (v := Ψ (stereoSouthE2 xy)) hn hpos
  exact hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts _ hb1 hb2 hb12 hb1N hb2N

lemma hopfNorth_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) :
    hopfNorth hK_comp hK_conv h0 hcharts Ψ xy = 0 ↔
      IsUmbilic (frontier K)
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)).1 := by
  have hu : ‖Ψ (stereoNorth xy)‖ = 1 := by simp [norm_stereoNorth]
  have hn : ‖outwardNormal hK_comp hK_conv h0 hcharts
      (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy))‖ = 1 :=
    norm_outwardNormal _ _ _ _ _
  have hpos := inner_pos_sphereToFrontier hK_comp hK_conv h0 hcharts Ψ (norm_stereoNorth xy)
  have he1u : inner ℝ (Ψ (stereoNorthE1 xy)) (Ψ (stereoNorth xy)) = 0 := by
    rw [Ψ.inner_map_map, inner_stereoNorthE1_pos]
  have he2u : inner ℝ (Ψ (stereoNorthE2 xy)) (Ψ (stereoNorth xy)) = 0 := by
    rw [Ψ.inner_map_map, inner_stereoNorthE2_pos]
  have hb1 : ‖frameTransport (Ψ (stereoNorth xy))
      (outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
      (Ψ (stereoNorthE1 xy))‖ = 1 := by
    rw [norm_frameTransport hu hn hpos he1u, Ψ.norm_map, norm_stereoNorthE1]
  have hb2 : ‖frameTransport (Ψ (stereoNorth xy))
      (outwardNormal hK_comp hK_conv h0 hcharts
        (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
      (Ψ (stereoNorthE2 xy))‖ = 1 := by
    rw [norm_frameTransport hu hn hpos he2u, Ψ.norm_map, norm_stereoNorthE2]
  have hb12 : inner ℝ
      (frameTransport (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
        (Ψ (stereoNorthE1 xy)))
      (frameTransport (Ψ (stereoNorth xy))
        (outwardNormal hK_comp hK_conv h0 hcharts
          (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)))
        (Ψ (stereoNorthE2 xy))) = 0 := by
    rw [inner_frameTransport hu hn hpos he1u he2u, Ψ.inner_map_map, inner_stereoNorthE1_E2]
  have hb1N := inner_frameTransport_right (u := Ψ (stereoNorth xy))
    (v := Ψ (stereoNorthE1 xy)) hn hpos
  have hb2N := inner_frameTransport_right (u := Ψ (stereoNorth xy))
    (v := Ψ (stereoNorthE2 xy)) hn hpos
  exact hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts _ hb1 hb2 hb12 hb1N hb2N

/-- Exact equator transition formula: the southern Hopf differential equals `exp(4iθ)` times
the northern Hopf differential along the equator `(cos θ, sin θ)`. -/
theorem hopfSouth_circle_eq {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (θ : ℝ) :
    hopfSouth hK_comp hK_conv h0 hcharts Ψ (Real.cos θ, Real.sin θ) =
      Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) *
        hopfNorth hK_comp hK_conv h0 hcharts Ψ (Real.cos θ, Real.sin θ) := by
  let xy : ℝ × ℝ := (Real.cos θ, Real.sin θ)
  have hpt : stereoSouth xy = stereoNorth xy := stereoSouth_eq_stereoNorth_circle θ
  let u := Ψ (stereoNorth xy)
  let p := sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)
  let n := outwardNormal hK_comp hK_conv h0 hcharts p
  have hp_eq : sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy) = p := by
    unfold sphereToFrontier
    congr 1
    ext1
    simp [hpt]
  have hu : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
  have hn : ‖n‖ = 1 := norm_outwardNormal _ _ _ _ _
  have hpos : 0 < 1 + inner ℝ u n :=
    inner_pos_sphereToFrontier hK_comp hK_conv h0 hcharts Ψ (norm_stereoNorth xy)
  have he1u : inner ℝ (Ψ (stereoNorthE1 xy)) u = 0 := by
    rw [Ψ.inner_map_map, inner_stereoNorthE1_pos]
  have he2u : inner ℝ (Ψ (stereoNorthE2 xy)) u = 0 := by
    rw [Ψ.inner_map_map, inner_stereoNorthE2_pos]
  let b₁ := frameTransport u n (Ψ (stereoNorthE1 xy))
  let b₂ := frameTransport u n (Ψ (stereoNorthE2 xy))
  have hb1 : ‖b₁‖ = 1 := by rw [norm_frameTransport hu hn hpos he1u, Ψ.norm_map, norm_stereoNorthE1]
  have hb2 : ‖b₂‖ = 1 := by rw [norm_frameTransport hu hn hpos he2u, Ψ.norm_map, norm_stereoNorthE2]
  have hb12 : inner ℝ b₁ b₂ = 0 := by
    rw [inner_frameTransport hu hn hpos he1u he2u, Ψ.inner_map_map, inner_stereoNorthE1_E2]
  have hb1N : inner ℝ b₁ n = 0 := inner_frameTransport_right hn hpos
  have hb2N : inner ℝ b₂ n = 0 := inner_frameTransport_right hn hpos
  have htr1 : frameTransport u n (Ψ (stereoSouthE1 xy)) =
      Real.cos (Real.pi + 2 * θ) • b₁ + Real.sin (Real.pi + 2 * θ) • b₂ := by
    rw [stereoSouthE1_circle_eq θ, map_add, map_smul, map_smul,
      frameTransport_add, frameTransport_smul, frameTransport_smul]
  have htr2 : frameTransport u n (Ψ (stereoSouthE2 xy)) =
      (-Real.sin (Real.pi + 2 * θ)) • b₁ + Real.cos (Real.pi + 2 * θ) • b₂ := by
    rw [stereoSouthE2_circle_eq θ, map_add, map_smul, map_smul,
      frameTransport_add, frameTransport_smul, frameTransport_smul]
  have hLHS : hopfSouth hK_comp hK_conv h0 hcharts Ψ xy =
      hopfComplex hK_comp hK_conv h0 hcharts p
        (frameTransport u n (Ψ (stereoSouthE1 xy)))
        (frameTransport u n (Ψ (stereoSouthE2 xy))) := by
    unfold hopfSouth
    simp only [hpt, u, p, n]
  rw [hLHS, htr1, htr2, hopfComplex_rotate hK_comp hK_conv h0 hcharts p hb1 hb2 hb12 hb1N hb2N]
  have hexp : Complex.exp (((2 * (Real.pi + 2 * θ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) := by
    have h1 : ((2 * (Real.pi + 2 * θ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I + ((4 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 :=
      (exp_real_mul_I_eq_one_iff (2 * Real.pi)).mpr ⟨1, by ring⟩
    rw [h2pi, one_mul]
  rw [hexp]
  rfl

/-- Every compact convex `C²` surface containing `0` in its interior admits at least one umbilic point. -/
theorem exists_umbilic_of_zero_mem_interior {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    ∃ p ∈ frontier K, IsUmbilic (frontier K) p := by
  by_contra hno
  push Not at hno
  let Ψ : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.refl ℝ E3
  let fS : ℝ × ℝ → ℂ := hopfSouth hK_comp hK_conv h0 hcharts Ψ
  let fN : ℝ × ℝ → ℂ := hopfNorth hK_comp hK_conv h0 hcharts Ψ
  have hfS_ne : ∀ xy : ℝ × ℝ, fS xy ≠ 0 := fun xy h => by
    have hu := (hopfSouth_eq_zero_iff hK_comp hK_conv h0 hcharts Ψ xy).mp h
    exact hno _ (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy)).2 hu
  have hfN_ne : ∀ xy : ℝ × ℝ, fN xy ≠ 0 := fun xy h => by
    have hu := (hopfNorth_eq_zero_iff hK_comp hK_conv h0 hcharts Ψ xy).mp h
    exact hno _ (sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy)).2 hu
  have hwS : windingInt (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = 0 :=
    windingInt_eq_zero_of_disk (continuous_hopfSouth hK_comp hK_conv h0 hcharts Ψ).continuousOn
      (fun xy _ => hfS_ne xy)
  have hwN : windingInt (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = 0 :=
    windingInt_eq_zero_of_disk (continuous_hopfNorth hK_comp hK_conv h0 hcharts Ψ).continuousOn
      (fun xy _ => hfN_ne xy)
  let e4 : ℝ → ℂ := fun t => Complex.exp ((((4 : ℤ) : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)
  have hloop_eq : (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) =
      fun t => e4 t * fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
    funext t
    have h := hopfSouth_circle_eq hK_comp hK_conv h0 hcharts Ψ (2 * Real.pi * t)
    have harg : (4 * (2 * Real.pi * t) : ℝ) = ((4 : ℤ) : ℝ) * (2 * Real.pi) * t := by push_cast; ring
    simpa [fS, fN, e4, harg] using h
  have he4_cont : ContinuousOn e4 (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous e4 :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact hc.continuousOn
  have he4_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, e4 t ≠ 0 := fun t _ => Complex.exp_ne_zero _
  have he4_cl : e4 1 = e4 0 := by
    simp only [e4, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (exp_real_mul_I_eq_one_iff (((4 : ℤ) : ℝ) * (2 * Real.pi))).mpr ⟨4, rfl⟩
  have hloopN_cont : ContinuousOn (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) :=
      (continuous_hopfNorth hK_comp hK_conv h0 hcharts Ψ).comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    exact hc.continuousOn
  have hloopN_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) ≠ 0 :=
    fun t _ => hfN_ne _
  have hloopN_cl : fN (Real.cos (2 * Real.pi * 1), Real.sin (2 * Real.pi * 1)) =
      fN (Real.cos (2 * Real.pi * 0), Real.sin (2 * Real.pi * 0)) := by
    simp [Real.cos_two_pi, Real.sin_two_pi]
  rw [hloop_eq, windingInt_mul he4_cont he4_ne he4_cl hloopN_cont hloopN_ne hloopN_cl,
    windingInt_exp_int 4, hwN] at hwS
  omega

/-- Every compact convex `C²` surface with nonempty interior admits at least one umbilic point. -/
theorem exists_umbilic {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    ∃ p ∈ frontier K, IsUmbilic (frontier K) p := by
  obtain ⟨a, ha⟩ := hK_int
  let K' : Set E3 := (· + a) ⁻¹' K
  let f_homeo : E3 ≃ₜ E3 := Homeomorph.addRight a
  have hK'_eq : K' = f_homeo ⁻¹' K := rfl
  have hK'_comp : IsCompact K' := f_homeo.isCompact_preimage.mpr hK_comp
  have hK'_conv : Convex ℝ K' := by
    intro x hx y hy c d hc hd hcd
    change (c • x + d • y) + a ∈ K
    have heq : (c • x + d • y) + a = c • (x + a) + d • (y + a) := by
      rw [smul_add, smul_add]
      have ha1 : c • a + d • a = a := by rw [← add_smul, hcd, one_smul]
      calc (c • x + d • y) + a = (c • x + d • y) + (c • a + d • a) := by rw [ha1]
        _ = (c • x + c • a) + (d • y + d • a) := by abel
    rw [heq]
    exact hK_conv hx hy hc hd hcd
  have hK'_int : (0 : E3) ∈ interior K' := by
    rw [hK'_eq, ← f_homeo.preimage_interior]
    simpa [f_homeo] using ha
  have hfr_eq : frontier K' = (· + a) ⁻¹' (frontier K) := by
    rw [hK'_eq, ← f_homeo.preimage_frontier]
    rfl
  have hK'_charts : ∀ p ∈ frontier K', ∃ Φ h, GraphChart (frontier K') p Φ h := by
    intro p hp
    rw [hfr_eq] at hp
    obtain ⟨Φ, h, hc⟩ := hcharts (p + a) hp
    refine ⟨Φ, h, ?_⟩
    rw [hfr_eq]
    have htr := (graphChart_translate (frontier K) (p + a) a Φ h).mpr hc
    simpa using htr
  obtain ⟨p', hp', hu'⟩ := exists_umbilic_of_zero_mem_interior hK'_comp hK'_conv hK'_int hK'_charts
  rw [hfr_eq] at hp' hu'
  refine ⟨p' + a, hp', ?_⟩
  have htr := (isUmbilic_translate (frontier K) (p' + a) a).mp (by simpa using hu')
  exact htr

/-- For any unit vector `u ∈ E3`, there exists a linear isometry `Ψ : E3 ≃ₗᵢ[ℝ] E3` with `Ψ (e3 2) = u`. -/
theorem exists_isometry_e3_two_eq {u : E3} (hu : ‖u‖ = 1) :
    ∃ Ψ : E3 ≃ₗᵢ[ℝ] E3, Ψ (e3 2) = u := by
  by_cases hneg : u = -e3 2
  · exact ⟨reflectZ, by rw [reflectZ_e3_two, hneg]⟩
  · set w : E3 := e3 2 + u
    have hw_ne : w ≠ 0 := by
      intro hz
      apply hneg
      have : u = -e3 2 := eq_neg_of_add_eq_zero_right hz
      exact this
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := by positivity
    have hw_norm_ne : ‖w‖ ^ 2 ≠ 0 := hw_norm_pos.ne'
    let toFun : E3 → E3 := fun v => (2 * inner ℝ v w / ‖w‖ ^ 2) • w - v
    have hinner_toFun : ∀ v : E3, inner ℝ (toFun v) w = inner ℝ v w := by
      intro v
      dsimp only [toFun]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [hw_norm_ne]
      ring
    have hinv : ∀ v : E3, toFun (toFun v) = v := by
      intro v
      dsimp only [toFun]
      rw [hinner_toFun v]
      abel
    let Ψ : E3 ≃ₗᵢ[ℝ] E3 :=
      { toFun := toFun
        invFun := toFun
        map_add' := fun x y => by
          simp only [toFun, inner_add_left, mul_add, add_div, add_smul]
          abel
        map_smul' := fun c x => by
          simp only [toFun, inner_smul_left, starRingEnd_apply, star_trivial, RingHom.id_apply,
            smul_sub, smul_smul]
          congr 2
          ring
        left_inv := hinv
        right_inv := hinv
        norm_map' := fun v => by
          change ‖toFun v‖ = ‖v‖
          have hsq : ‖toFun v‖ ^ 2 = ‖v‖ ^ 2 := by
            dsimp only [toFun]
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              inner_sub_left, inner_sub_right, inner_sub_right,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w v]
            simp only [starRingEnd_apply, star_trivial]
            field_simp [hw_norm_ne]
            ring
          nlinarith [norm_nonneg (toFun v), norm_nonneg v] }
    refine ⟨Ψ, ?_⟩
    change (2 * inner ℝ (e3 2) w / ‖w‖ ^ 2) • w - e3 2 = u
    have hw_sq : ‖w‖ ^ 2 = 2 * inner ℝ (e3 2) w := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [w]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, norm_e3, hu, real_inner_comm u (e3 2)]
      ring
    rw [← hw_sq, div_self hw_norm_ne, one_smul]
    dsimp only [w]
    abel

/-- If `p₀` is the unique umbilic point on `frontier K` (with `0 ∈ interior K`), and `Ψ` sends `e3 2`
to the radial unit direction of `p₀`, then for every radius `r ∈ (0, 1]` the northern stereographic
Hopf differential loop of radius `r` around `p₀` has winding number `-4`. -/
theorem sole_umbilic_winding_eq_neg_four {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p₀ : frontier K} (hsole : ∀ q : frontier K, q ≠ p₀ → ¬ IsUmbilic (frontier K) q.1)
    {Ψ : E3 ≃ₗᵢ[ℝ] E3} (hΨ : Ψ (e3 2) = (radialHomeo hK_comp hK_conv h0 p₀ : E3))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    windingInt (fun t => hopfNorth hK_comp hK_conv h0 hcharts Ψ
      (r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t))) = -4 := by
  let fS : ℝ × ℝ → ℂ := hopfSouth hK_comp hK_conv h0 hcharts Ψ
  let fN : ℝ × ℝ → ℂ := hopfNorth hK_comp hK_conv h0 hcharts Ψ
  have hS_ne_p₀ : ∀ xy : ℝ × ℝ, xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 →
      sphereToFrontier hK_comp hK_conv h0 Ψ (stereoSouth xy) (norm_stereoSouth xy) ≠ p₀ := by
    intro xy hxy heq
    have h1 := congrArg (fun q => (radialHomeo hK_comp hK_conv h0 q : E3)) heq
    simp only [sphereToFrontier, Homeomorph.apply_symm_apply] at h1
    rw [← hΨ] at h1
    have h2 : stereoSouth xy = e3 2 := Ψ.injective h1
    have h3 := congrArg (fun v : E3 => v 2) h2
    simp only [stereoSouth, vec3_apply_two, e3_apply, ↓reduceIte] at h3
    have hd : 0 < 1 + xy.1 ^ 2 + xy.2 ^ 2 := stereo_denom_pos xy
    have hle : (xy.1 ^ 2 + xy.2 ^ 2 - 1) / (1 + xy.1 ^ 2 + xy.2 ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    linarith
  have hN_ne_p₀ : ∀ xy : ℝ × ℝ, 0 < xy.1 ^ 2 + xy.2 ^ 2 →
      sphereToFrontier hK_comp hK_conv h0 Ψ (stereoNorth xy) (norm_stereoNorth xy) ≠ p₀ := by
    intro xy hxy heq
    have h1 := congrArg (fun q => (radialHomeo hK_comp hK_conv h0 q : E3)) heq
    simp only [sphereToFrontier, Homeomorph.apply_symm_apply] at h1
    rw [← hΨ] at h1
    have h2 : stereoNorth xy = e3 2 := Ψ.injective h1
    have h3 := congrArg (fun v : E3 => v 2) h2
    simp only [stereoNorth, vec3_apply_two, e3_apply, ↓reduceIte] at h3
    have hd : 0 < 1 + xy.1 ^ 2 + xy.2 ^ 2 := stereo_denom_pos xy
    have hlt : (1 - xy.1 ^ 2 - xy.2 ^ 2) / (1 + xy.1 ^ 2 + xy.2 ^ 2) < 1 := by
      rw [div_lt_one hd]
      linarith
    linarith
  have hfS_ne : ∀ xy : ℝ × ℝ, xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 → fS xy ≠ 0 := by
    intro xy hxy hzero
    have hu := (hopfSouth_eq_zero_iff hK_comp hK_conv h0 hcharts Ψ xy).mp hzero
    exact hsole _ (hS_ne_p₀ xy hxy) hu
  have hfN_ne : ∀ xy : ℝ × ℝ, 0 < xy.1 ^ 2 + xy.2 ^ 2 → fN xy ≠ 0 := by
    intro xy hxy hzero
    have hu := (hopfNorth_eq_zero_iff hK_comp hK_conv h0 hcharts Ψ xy).mp hzero
    exact hsole _ (hN_ne_p₀ xy hxy) hu
  have hwS : windingInt (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = 0 :=
    windingInt_eq_zero_of_disk (continuous_hopfSouth hK_comp hK_conv h0 hcharts Ψ).continuousOn hfS_ne
  let e4 : ℝ → ℂ := fun t => Complex.exp ((((4 : ℤ) : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)
  have hloop_eq : (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) =
      fun t => e4 t * fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
    funext t
    have h := hopfSouth_circle_eq hK_comp hK_conv h0 hcharts Ψ (2 * Real.pi * t)
    have harg : (4 * (2 * Real.pi * t) : ℝ) = ((4 : ℤ) : ℝ) * (2 * Real.pi) * t := by push_cast; ring
    simpa [fS, fN, e4, harg] using h
  have he4_cont : ContinuousOn e4 (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous e4 :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact hc.continuousOn
  have he4_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, e4 t ≠ 0 := fun t _ => Complex.exp_ne_zero _
  have he4_cl : e4 1 = e4 0 := by
    simp only [e4, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (exp_real_mul_I_eq_one_iff (((4 : ℤ) : ℝ) * (2 * Real.pi))).mpr ⟨4, rfl⟩
  have hloopN_cont : ContinuousOn (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))
      (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous (fun t : ℝ => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) :=
      (continuous_hopfNorth hK_comp hK_conv h0 hcharts Ψ).comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    exact hc.continuousOn
  have hloopN_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) ≠ 0 := fun t _ =>
    hfN_ne _ (by rw [Real.cos_sq_add_sin_sq]; norm_num)
  have hloopN_cl : fN (Real.cos (2 * Real.pi * 1), Real.sin (2 * Real.pi * 1)) =
      fN (Real.cos (2 * Real.pi * 0), Real.sin (2 * Real.pi * 0)) := by
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hwN1 : windingInt (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = -4 := by
    rw [hloop_eq, windingInt_mul he4_cont he4_ne he4_cl hloopN_cont hloopN_ne hloopN_cl,
      windingInt_exp_int 4] at hwS
    omega
  let H : ℝ × ℝ → ℂ := fun st =>
    let ρ := (1 - st.1) * r + st.1
    fN (ρ * Real.cos (2 * Real.pi * st.2), ρ * Real.sin (2 * Real.pi * st.2))
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hρ : Continuous (fun st : ℝ × ℝ => (1 - st.1) * r + st.1) :=
      ((continuous_const.sub continuous_fst).mul continuous_const).add continuous_fst
    have hmap : Continuous (fun st : ℝ × ℝ =>
        (((1 - st.1) * r + st.1) * Real.cos (2 * Real.pi * st.2),
         ((1 - st.1) * r + st.1) * Real.sin (2 * Real.pi * st.2))) :=
      (hρ.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).prodMk
        (hρ.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd)))
    exact ((continuous_hopfNorth hK_comp hK_conv h0 hcharts Ψ).comp hmap).continuousOn
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0 := by
    intro s hs t _
    apply hfN_ne
    have hρ_pos : 0 < (1 - s) * r + s := by nlinarith [hs.1, hs.2, hr0, hr1]
    have hsq : (((1 - s) * r + s) * Real.cos (2 * Real.pi * t)) ^ 2 +
        (((1 - s) * r + s) * Real.sin (2 * Real.pi * t)) ^ 2 = ((1 - s) * r + s) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
      nlinarith
    rw [hsq]
    positivity
  have hH_cl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
    intro s _
    simp [H, Real.cos_two_pi, Real.sin_two_pi]
  have hhom := windingInt_homotopic hH_cont hH_ne hH_cl
  have h0_eq : (fun t => H (0, t)) = fun t =>
      fN (r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t)) := by
    funext t; simp [H]
  have h1_eq : (fun t => H (1, t)) = fun t =>
      fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
    funext t; simp [H]
  rw [h0_eq, h1_eq] at hhom
  rw [hhom, hwN1]

/-! ### Pillar 8: Intrinsic Gauss curvature, umbilical inequality `H² - |Q|² = K`, and flat-point umbilicity -/

/-- Basis-independent intrinsic Gauss curvature `K = ((tr B)² - tr(B²)) / 2` on `frontier K`. -/
noncomputable def gaussCurv {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) : ℝ :=
  let B := secondFF hK_comp hK_conv h0 hcharts p
  ((2 * halfTraceFF hK_comp hK_conv h0 hcharts p) ^ 2 -
    ((B (e3 0) (e3 0)) ^ 2 + (B (e3 1) (e3 1)) ^ 2 + (B (e3 2) (e3 2)) ^ 2 +
      2 * (B (e3 0) (e3 1)) ^ 2 + 2 * (B (e3 0) (e3 2)) ^ 2 + 2 * (B (e3 1) (e3 2)) ^ 2)) / 2

/-- Continuity of the intrinsic Gauss curvature on `frontier K`. -/
theorem continuous_gaussCurv {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) :
    Continuous (gaussCurv hK_comp hK_conv h0 hcharts) := by
  have hc := continuous_secondFF hK_comp hK_conv h0 hcharts
  have hB : ∀ i j : Fin 3, Continuous (fun p : frontier K =>
      secondFF hK_comp hK_conv h0 hcharts p (e3 i) (e3 j)) := fun i j => by
    refine hc.comp (f := fun p : frontier K => (p, e3 i, e3 j)) ?_
    exact continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hH : Continuous (halfTraceFF hK_comp hK_conv h0 hcharts) :=
    continuous_halfTraceFF hK_comp hK_conv h0 hcharts
  have h00 := (hB 0 0).pow 2
  have h11 := (hB 1 1).pow 2
  have h22 := (hB 2 2).pow 2
  have h01 := (continuous_const (y := (2 : ℝ))).mul ((hB 0 1).pow 2)
  have h02 := (continuous_const (y := (2 : ℝ))).mul ((hB 0 2).pow 2)
  have h12 := (continuous_const (y := (2 : ℝ))).mul ((hB 1 2).pow 2)
  have hsum : Continuous (fun p : frontier K =>
      (secondFF hK_comp hK_conv h0 hcharts p (e3 0) (e3 0)) ^ 2 +
      (secondFF hK_comp hK_conv h0 hcharts p (e3 1) (e3 1)) ^ 2 +
      (secondFF hK_comp hK_conv h0 hcharts p (e3 2) (e3 2)) ^ 2 +
      2 * (secondFF hK_comp hK_conv h0 hcharts p (e3 0) (e3 1)) ^ 2 +
      2 * (secondFF hK_comp hK_conv h0 hcharts p (e3 0) (e3 2)) ^ 2 +
      2 * (secondFF hK_comp hK_conv h0 hcharts p (e3 1) (e3 2)) ^ 2) :=
    ((((h00.add h11).add h22).add h01).add h02).add h12
  have htr : Continuous (fun p : frontier K =>
      (2 * halfTraceFF hK_comp hK_conv h0 hcharts p) ^ 2) :=
    ((continuous_const (y := (2 : ℝ))).mul hH).pow 2
  exact (htr.sub hsum).div_const 2

/-- In any orthonormal tangent basis `(b₁, b₂)` of `N(p)ᗮ`, the intrinsic Gauss curvature equals
`B(b₁, b₁) * B(b₂, b₂) - B(b₁, b₂)²`. -/
theorem gaussCurv_eq_of_orthonormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    gaussCurv hK_comp hK_conv h0 hcharts p =
      secondFF hK_comp hK_conv h0 hcharts p b₁ b₁ *
        secondFF hK_comp hK_conv h0 hcharts p b₂ b₂ -
        (secondFF hK_comp hK_conv h0 hcharts p b₁ b₂) ^ 2 := by
  let B := secondFF hK_comp hK_conv h0 hcharts p
  let Np := outwardNormal hK_comp hK_conv h0 hcharts p
  have hNp : ‖Np‖ = 1 := norm_outwardNormal hK_comp hK_conv h0 hcharts p
  have hb₂₁ : inner ℝ b₂ b₁ = 0 := by rw [real_inner_comm, hb₁₂]
  have hb₁N' : inner ℝ b₁ Np = 0 := hb₁N
  have hb₂N' : inner ℝ b₂ Np = 0 := hb₂N
  have hNb₁ : inner ℝ Np b₁ = 0 := by rw [real_inner_comm, hb₁N']
  have hNb₂ : inner ℝ Np b₂ = 0 := by rw [real_inner_comm, hb₂N']
  have hdecomp : ∀ w : E3,
      w = inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ + inner ℝ w Np • Np := by
    intro w
    have hnorm : ∀ z : E3, inner ℝ z b₁ = 0 → inner ℝ z b₂ = 0 → inner ℝ z Np = 0 → z = 0 := by
      intro z hz1 hz2 hzN
      have hspan : Submodule.span ℝ ({b₁, b₂, Np} : Set E3) = ⊤ := by
        have hli : LinearIndependent ℝ ![b₁, b₂, Np] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have heq : c 0 • b₁ + c 1 • b₂ + c 2 • Np = 0 := by
            simpa [Fin.sum_univ_three, add_assoc] using hc
          have h0' : c 0 = 0 := by
            have := congrArg (fun v => inner ℝ v b₁) heq
            simp only [inner_add_left, inner_smul_left, inner_zero_left, starRingEnd_apply,
              star_trivial, real_inner_self_eq_norm_sq, hb₁, one_pow, mul_one,
              hb₂₁, hNb₁, mul_zero, add_zero] at this
            exact this
          have h1' : c 1 = 0 := by
            have := congrArg (fun v => inner ℝ v b₂) heq
            simp only [inner_add_left, inner_smul_left, inner_zero_left, starRingEnd_apply,
              star_trivial, real_inner_self_eq_norm_sq, hb₂, one_pow, mul_one,
              hb₁₂, hNb₂, mul_zero, zero_add, add_zero] at this
            exact this
          have h2' : c 2 = 0 := by
            have := congrArg (fun v => inner ℝ v Np) heq
            simp only [inner_add_left, inner_smul_left, inner_zero_left, starRingEnd_apply,
              star_trivial, real_inner_self_eq_norm_sq, hNp, one_pow, mul_one,
              hb₁N', hb₂N', mul_zero, zero_add] at this
            exact this
          intro i; fin_cases i <;> assumption
        have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![b₁, b₂, Np])) =
            Module.finrank ℝ E3 := by
          rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin]
          simp
        have htop := Submodule.eq_top_of_finrank_eq hcard
        have hrange : Set.range ![b₁, b₂, Np] = ({b₁, b₂, Np} : Set E3) := by
          ext x
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        rwa [hrange] at htop
      have hz_mem : z ∈ Submodule.span ℝ ({b₁, b₂, Np} : Set E3) := hspan ▸ Submodule.mem_top
      have hz_orth : inner ℝ z z = 0 := by
        refine Submodule.span_induction (p := fun y _ => inner ℝ z y = 0) ?_ ?_ ?_ ?_ hz_mem
        · intro y hy
          rcases hy with rfl | rfl | rfl <;> assumption
        · exact inner_zero_right z
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      exact inner_self_eq_zero.mp hz_orth
    have hdiff : w - (inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ + inner ℝ w Np • Np) = 0 := by
      apply hnorm
      · simp [inner_sub_left, inner_add_left, inner_smul_left, hb₁, hb₂₁, hNb₁]
      · simp [inner_sub_left, inner_add_left, inner_smul_left, hb₂, hb₁₂, hNb₂]
      · simp [inner_sub_left, inner_add_left, inner_smul_left, hNp, hb₁N', hb₂N']
    exact sub_eq_zero.mp hdiff
  have hparseval : ∀ w : E3,
      (B w (e3 0)) ^ 2 + (B w (e3 1)) ^ 2 + (B w (e3 2)) ^ 2 =
        (B w b₁) ^ 2 + (B w b₂) ^ 2 := by
    intro w
    let v : E3 := B w b₁ • b₁ + B w b₂ • b₂
    have hBw : ∀ u : E3, B w u = inner ℝ u v := by
      intro u
      have hu := hdecomp u
      conv_lhs => rw [hu]
      simp only [B, Np, secondFF_add_right, secondFF_smul_right, secondFF_normal_right,
        mul_zero, add_zero, v, inner_add_right, inner_smul_right]
      ring
    have hsum_e3 : (inner ℝ (e3 0) v) ^ 2 + (inner ℝ (e3 1) v) ^ 2 + (inner ℝ (e3 2) v) ^ 2 =
        ‖v‖ ^ 2 := by
      simp only [inner_e3_left]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      simp only [star_trivial]
      ring
    have hv_norm : ‖v‖ ^ 2 = (B w b₁) ^ 2 + (B w b₂) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hb₁, hb₂, one_pow,
        hb₁₂, hb₂₁]
      ring
    rw [hBw (e3 0), hBw (e3 1), hBw (e3 2), hsum_e3, hv_norm]
  have hsymm : ∀ u v : E3, B u v = B v u := secondFF_symm hK_comp hK_conv h0 hcharts p
  have htrB2 :
      (B (e3 0) (e3 0)) ^ 2 + (B (e3 1) (e3 1)) ^ 2 + (B (e3 2) (e3 2)) ^ 2 +
        2 * (B (e3 0) (e3 1)) ^ 2 + 2 * (B (e3 0) (e3 2)) ^ 2 + 2 * (B (e3 1) (e3 2)) ^ 2 =
      (B b₁ b₁) ^ 2 + 2 * (B b₁ b₂) ^ 2 + (B b₂ b₂) ^ 2 := by
    have h0' := hparseval (e3 0)
    have h1' := hparseval (e3 1)
    have h2' := hparseval (e3 2)
    have hb1' := hparseval b₁
    have hb2' := hparseval b₂
    have hs10 : B (e3 1) (e3 0) = B (e3 0) (e3 1) := hsymm _ _
    have hs20 : B (e3 2) (e3 0) = B (e3 0) (e3 2) := hsymm _ _
    have hs21 : B (e3 2) (e3 1) = B (e3 1) (e3 2) := hsymm _ _
    have hsb10 : B (e3 0) b₁ = B b₁ (e3 0) := hsymm _ _
    have hsb11 : B (e3 1) b₁ = B b₁ (e3 1) := hsymm _ _
    have hsb12 : B (e3 2) b₁ = B b₁ (e3 2) := hsymm _ _
    have hsb20 : B (e3 0) b₂ = B b₂ (e3 0) := hsymm _ _
    have hsb21 : B (e3 1) b₂ = B b₂ (e3 1) := hsymm _ _
    have hsb22 : B (e3 2) b₂ = B b₂ (e3 2) := hsymm _ _
    have hsb21' : B b₂ b₁ = B b₁ b₂ := hsymm _ _
    rw [hs10] at h1'
    rw [hs20, hs21] at h2'
    rw [hsb10, hsb20] at h0'
    rw [hsb11, hsb21] at h1'
    rw [hsb12, hsb22] at h2'
    rw [hsb21'] at hb2'
    linarith
  have htrB : 2 * halfTraceFF hK_comp hK_conv h0 hcharts p = B b₁ b₁ + B b₂ b₂ :=
    (secondFF_trace_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N).symm
  unfold gaussCurv
  change ((2 * halfTraceFF hK_comp hK_conv h0 hcharts p) ^ 2 -
    ((B (e3 0) (e3 0)) ^ 2 + (B (e3 1) (e3 1)) ^ 2 + (B (e3 2) (e3 2)) ^ 2 +
      2 * (B (e3 0) (e3 1)) ^ 2 + 2 * (B (e3 0) (e3 2)) ^ 2 + 2 * (B (e3 1) (e3 2)) ^ 2)) / 2 =
    B b₁ b₁ * B b₂ b₂ - (B b₁ b₂) ^ 2
  rw [htrB, htrB2]
  ring

/-- The mean curvature `halfTraceFF` is nonnegative on a convex `C²` surface. -/
theorem halfTraceFF_nonneg {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    0 ≤ halfTraceFF hK_comp hK_conv h0 hcharts p := by
  unfold halfTraceFF
  have h0' := secondFF_nonneg hK_comp hK_conv h0 hcharts p (e3 0)
  have h1' := secondFF_nonneg hK_comp hK_conv h0 hcharts p (e3 1)
  have h2' := secondFF_nonneg hK_comp hK_conv h0 hcharts p (e3 2)
  linarith

/-- The Gauss curvature `gaussCurv` is nonnegative on a convex `C²` surface. -/
theorem gaussCurv_nonneg {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    0 ≤ gaussCurv hK_comp hK_conv h0 hcharts p := by
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  let b₁ : E3 := Φ (e3 0)
  let b₂ : E3 := Φ (e3 1)
  have hb₁ : ‖b₁‖ = 1 := by simp [b₁, norm_e3]
  have hb₂ : ‖b₂‖ = 1 := by simp [b₂, norm_e3]
  have hb₁₂ : inner ℝ b₁ b₂ = 0 := by simp [b₁, b₂, inner_e3, e3_apply]
  have hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [b₁, outwardNormal, Φ, inner_e3, e3_apply]
  have hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [b₂, outwardNormal, Φ, inner_e3, e3_apply]
  rw [gaussCurv_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N]
  let B := secondFF hK_comp hK_conv h0 hcharts p
  change 0 ≤ B b₁ b₁ * B b₂ b₂ - (B b₁ b₂) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ B b₁ b₁ + 2 * t * B b₁ b₂ + t ^ 2 * B b₂ b₂ := by
    intro t
    have hnn := secondFF_nonneg hK_comp hK_conv h0 hcharts p (b₁ + t • b₂)
    simp only [secondFF_add_left, secondFF_add_right, secondFF_smul_left, secondFF_smul_right] at hnn
    have hsym := secondFF_symm hK_comp hK_conv h0 hcharts p b₂ b₁
    change 0 ≤ B b₁ b₁ + t * B b₂ b₁ + t * (B b₁ b₂ + t * B b₂ b₂) at hnn
    change B b₂ b₁ = B b₁ b₂ at hsym
    rw [hsym] at hnn
    linarith
  have h22_nn : 0 ≤ B b₂ b₂ := secondFF_nonneg hK_comp hK_conv h0 hcharts p b₂
  by_cases h22 : B b₂ b₂ = 0
  · have h12 : B b₁ b₂ = 0 := by
      by_contra hne
      have hq := hquad (-(B b₁ b₁ + 1) / (2 * B b₁ b₂))
      rw [h22, mul_zero, add_zero] at hq
      have hmul : 2 * (-(B b₁ b₁ + 1) / (2 * B b₁ b₂)) * B b₁ b₂ = -(B b₁ b₁ + 1) := by
        field_simp [hne]
      linarith
    rw [h22, h12]
    norm_num
  · have h22_pos : 0 < B b₂ b₂ := lt_of_le_of_ne h22_nn (Ne.symm h22)
    have hq := hquad (-B b₁ b₂ / B b₂ b₂)
    have hmul : 0 ≤ B b₂ b₂ * (B b₁ b₁ + 2 * (-B b₁ b₂ / B b₂ b₂) * B b₁ b₂ +
        (-B b₁ b₂ / B b₂ b₂) ^ 2 * B b₂ b₂) := mul_nonneg h22_pos.le hq
    have hsimp : B b₂ b₂ * (B b₁ b₁ + 2 * (-B b₁ b₂ / B b₂ b₂) * B b₁ b₂ +
        (-B b₁ b₂ / B b₂ b₂) ^ 2 * B b₂ b₂) = B b₁ b₁ * B b₂ b₂ - (B b₁ b₂) ^ 2 := by
      field_simp [h22]
      ring
    linarith

/-- Fundamental umbilical identity: `H² - |Q|² = K` in any orthonormal tangent frame `(b₁, b₂)`. -/
theorem halfTraceFF_sq_sub_norm_hopfComplex {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ b₂ : E3}
    (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (hb₁₂ : inner ℝ b₁ b₂ = 0)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0)
    (hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    (halfTraceFF hK_comp hK_conv h0 hcharts p) ^ 2 -
        ‖hopfComplex hK_comp hK_conv h0 hcharts p b₁ b₂‖ ^ 2 =
      gaussCurv hK_comp hK_conv h0 hcharts p := by
  rw [gaussCurv_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N]
  have htr := secondFF_trace_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
  have hnorm : ‖hopfComplex hK_comp hK_conv h0 hcharts p b₁ b₂‖ ^ 2 =
      (tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁) ^ 2 +
        (tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold hopfComplex
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_sub, add_zero]
    ring
  rw [hnorm]
  unfold tracelessFF
  have hpb1 : projTangent hK_comp hK_conv h0 hcharts p b₁ = b₁ := by
    simp [projTangent, hb₁N]
  have hpb2 : projTangent hK_comp hK_conv h0 hcharts p b₂ = b₂ := by
    simp [projTangent, hb₂N]
  rw [hpb1, hpb2, real_inner_self_eq_norm_sq, hb₁, one_pow, hb₁₂]
  have hH : halfTraceFF hK_comp hK_conv h0 hcharts p =
      (secondFF hK_comp hK_conv h0 hcharts p b₁ b₁ +
        secondFF hK_comp hK_conv h0 hcharts p b₂ b₂) / 2 := by linarith
  rw [hH]
  ring

/-- Umbilical inequality: `K ≤ H²`, with equality if and only if `p` is an umbilic point. -/
theorem isUmbilic_iff_halfTraceFF_sq_eq_gaussCurv {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    IsUmbilic (frontier K) p.1 ↔
      (halfTraceFF hK_comp hK_conv h0 hcharts p) ^ 2 = gaussCurv hK_comp hK_conv h0 hcharts p := by
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  let b₁ : E3 := Φ (e3 0)
  let b₂ : E3 := Φ (e3 1)
  have hb₁ : ‖b₁‖ = 1 := by simp [b₁, norm_e3]
  have hb₂ : ‖b₂‖ = 1 := by simp [b₂, norm_e3]
  have hb₁₂ : inner ℝ b₁ b₂ = 0 := by simp [b₁, b₂, inner_e3, e3_apply]
  have hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [b₁, outwardNormal, Φ, inner_e3, e3_apply]
  have hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [b₂, outwardNormal, Φ, inner_e3, e3_apply]
  have hid := halfTraceFF_sq_sub_norm_hopfComplex hK_comp hK_conv h0 hcharts p
    hb₁ hb₂ hb₁₂ hb₁N hb₂N
  rw [← hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N]
  constructor
  · intro hz
    rw [hz, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
    exact hid
  · intro heq
    have hsq : ‖hopfComplex hK_comp hK_conv h0 hcharts p b₁ b₂‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Every flat point (where `halfTraceFF = 0`) on a convex `C²` surface is an umbilic point. -/
theorem isUmbilic_of_halfTraceFF_eq_zero {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p : frontier K} (hH : halfTraceFF hK_comp hK_conv h0 hcharts p = 0) :
    IsUmbilic (frontier K) p.1 := by
  rw [isUmbilic_iff_halfTraceFF_sq_eq_gaussCurv hK_comp hK_conv h0 hcharts p]
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  have hb₁ : ‖Φ (e3 0)‖ = 1 := by simp [norm_e3]
  have hb₂ : ‖Φ (e3 1)‖ = 1 := by simp [norm_e3]
  have hb₁₂ : inner ℝ (Φ (e3 0)) (Φ (e3 1)) = 0 := by simp [inner_e3, e3_apply]
  have hb₁N : inner ℝ (Φ (e3 0)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [outwardNormal, Φ, inner_e3, e3_apply]
  have hb₂N : inner ℝ (Φ (e3 1)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    simp [outwardNormal, Φ, inner_e3, e3_apply]
  have hid := halfTraceFF_sq_sub_norm_hopfComplex hK_comp hK_conv h0 hcharts p
    hb₁ hb₂ hb₁₂ hb₁N hb₂N
  have hKnn := gaussCurv_nonneg hK_comp hK_conv h0 hcharts p
  have hnn : 0 ≤ ‖hopfComplex hK_comp hK_conv h0 hcharts p (Φ (e3 0)) (Φ (e3 1))‖ ^ 2 :=
    sq_nonneg _
  rw [hH, zero_pow two_ne_zero] at hid ⊢
  linarith

/-- Reduction of the Carathéodory conjecture to the unique-umbilic contradiction with `0 ∈ interior K`:
if every compact convex `C²` surface with `0 ∈ interior K` cannot have a unique umbilic point,
then every compact convex `C²` surface with nonempty interior has at least two distinct umbilics. -/
theorem caratheodory_of_no_unique_umbilic
    (hno_unique : ∀ K : Set E3,
      IsCompact K → Convex ℝ K → (0 : E3) ∈ interior K →
      (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
      ∀ p₀ : frontier K,
        IsUmbilic (frontier K) p₀.1 →
        (∀ q : frontier K, q ≠ p₀ → ¬ IsUmbilic (frontier K) q.1) →
        False) :
    ∀ K : Set E3,
      IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h) →
      ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
        IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q := by
  intro K hK_comp hK_conv hK_int hcharts
  obtain ⟨a, ha⟩ := hK_int
  let K' : Set E3 := (· + a) ⁻¹' K
  let f_homeo : E3 ≃ₜ E3 := Homeomorph.addRight a
  have hK'_eq : K' = f_homeo ⁻¹' K := rfl
  have hK'_comp : IsCompact K' := f_homeo.isCompact_preimage.mpr hK_comp
  have hK'_conv : Convex ℝ K' := by
    intro x hx y hy c d hc hd hcd
    change (c • x + d • y) + a ∈ K
    have heq : (c • x + d • y) + a = c • (x + a) + d • (y + a) := by
      rw [smul_add, smul_add]
      have ha1 : c • a + d • a = a := by rw [← add_smul, hcd, one_smul]
      calc (c • x + d • y) + a = (c • x + d • y) + (c • a + d • a) := by rw [ha1]
        _ = (c • x + c • a) + (d • y + d • a) := by abel
    rw [heq]
    exact hK_conv hx hy hc hd hcd
  have hK'_int : (0 : E3) ∈ interior K' := by
    rw [hK'_eq, ← f_homeo.preimage_interior]
    simpa [f_homeo] using ha
  have hfr_eq : frontier K' = (· + a) ⁻¹' (frontier K) := by
    rw [hK'_eq, ← f_homeo.preimage_frontier]
    rfl
  have hK'_charts : ∀ p ∈ frontier K', ∃ Φ h, GraphChart (frontier K') p Φ h := by
    intro p hp
    rw [hfr_eq] at hp
    obtain ⟨Φ, h, hc⟩ := hcharts (p + a) hp
    refine ⟨Φ, h, ?_⟩
    rw [hfr_eq]
    have htr := (graphChart_translate (frontier K) (p + a) a Φ h).mpr hc
    simpa using htr
  obtain ⟨p₀, hp₀, hu₀⟩ := exists_umbilic_of_zero_mem_interior hK'_comp hK'_conv hK'_int hK'_charts
  by_contra hno_two
  push Not at hno_two
  apply hno_unique K' hK'_comp hK'_conv hK'_int hK'_charts ⟨p₀, hp₀⟩ hu₀
  intro q hqne hqu
  have hp₀_mem : p₀ + a ∈ frontier K := by simpa [hfr_eq] using hp₀
  have hq_mem : q.1 + a ∈ frontier K := by simpa [hfr_eq] using q.2
  have hp₀_u : IsUmbilic (frontier K) (p₀ + a) := by
    rw [hfr_eq] at hu₀
    exact (isUmbilic_translate (frontier K) (p₀ + a) a).mp (by simpa using hu₀)
  have hq_u : IsUmbilic (frontier K) (q.1 + a) := by
    have hqu' : IsUmbilic ((· + a) ⁻¹' frontier K) q.1 := hfr_eq ▸ hqu
    exact (isUmbilic_translate (frontier K) (q.1 + a) a).mp (by simpa using hqu')
  have hne : p₀ + a ≠ q.1 + a := by
    intro h
    apply hqne
    ext1
    exact (add_right_cancel h).symm
  exact hno_two (p₀ + a) hp₀_mem (q.1 + a) hq_mem hne hp₀_u hq_u

/-! ### Pillar 9: Homogeneous Loewner-4 obstruction and radial-harmonic energy identity -/

/-- The complex Hessian `f_{xx} - f_{yy} - 2i f_{xy} = 4 ∂_z² f` of `f : E2 → ℝ` at `x`. -/
noncomputable def complexHessian (f : E2 → ℝ) (x : E2) : ℂ :=
  ((iteratedFDeriv ℝ 2 f x ![e2 0, e2 0] - iteratedFDeriv ℝ 2 f x ![e2 1, e2 1] : ℝ) : ℂ) -
    ((2 * iteratedFDeriv ℝ 2 f x ![e2 0, e2 1] : ℝ) : ℂ) * Complex.I

/-- Unit circle vector `u(θ) = (cos θ, sin θ)` in `E2`. -/
noncomputable def circleVec (θ : ℝ) : E2 :=
  Real.cos θ • e2 0 + Real.sin θ • e2 1

/-- Unit tangent vector `u'(θ) = (-sin θ, cos θ)` in `E2`. -/
noncomputable def circleTan (θ : ℝ) : E2 :=
  (-Real.sin θ) • e2 0 + Real.cos θ • e2 1

lemma hasDerivAt_circleVec (θ : ℝ) : HasDerivAt circleVec (circleTan θ) θ := by
  unfold circleVec circleTan
  exact ((Real.hasDerivAt_cos θ).smul_const (e2 0)).add ((Real.hasDerivAt_sin θ).smul_const (e2 1))

lemma hasDerivAt_circleTan (θ : ℝ) : HasDerivAt circleTan (-circleVec θ) θ := by
  unfold circleTan circleVec
  have h1 : HasDerivAt (fun t => (-Real.sin t) • e2 0) ((-Real.cos θ) • e2 0) θ :=
    (Real.hasDerivAt_sin θ).neg.smul_const (e2 0)
  have h2 : HasDerivAt (fun t => Real.cos t • e2 1) ((-Real.sin θ) • e2 1) θ :=
    (Real.hasDerivAt_cos θ).smul_const (e2 1)
  have h3 := h1.add h2
  have heq : (-Real.cos θ) • e2 0 + (-Real.sin θ) • e2 1 = -(Real.cos θ • e2 0 + Real.sin θ • e2 1) := by
    simp [neg_smul]
    abel
  rwa [heq] at h3

/-- Normalized polar complex Hessian `4 z² ∂_z² (r^d g(θ)) / r^d` on `[0, 1]` with `θ = 2π t`. -/
noncomputable def polarHomogHopf (d : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  let θ := 2 * Real.pi * t
  ((d * (d - 2) * g θ - deriv (deriv g) θ : ℝ) : ℂ) -
    ((2 * (d - 1) * deriv g θ : ℝ) : ℂ) * Complex.I

lemma polarHomogHopf_neg (d : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    polarHomogHopf d (fun θ => -g θ) t = -polarHomogHopf d g t := by
  unfold polarHomogHopf
  dsimp only
  have hd1 : deriv (fun θ => -g θ) = fun θ => -deriv g θ := by
    funext θ
    exact deriv.neg
  have hd2 : deriv (deriv (fun θ => -g θ)) (2 * Real.pi * t) =
      -deriv (deriv g) (2 * Real.pi * t) := by
    rw [hd1]
    exact deriv.neg
  rw [hd2, hd1]
  push_cast
  ring

lemma deriv_periodic_of_periodic {g : ℝ → ℝ} {T : ℝ} (hper : ∀ θ, g (θ + T) = g θ) :
    ∀ θ, deriv g (θ + T) = deriv g θ := by
  intro θ
  have h1 : deriv (fun x => g (x + T)) θ = deriv g (θ + T) := by
    simpa using (deriv_comp_add_const g T θ)
  have h2 : (fun x => g (x + T)) = g := funext hper
  rw [← h1, h2]

lemma polarHomogHopf_continuousOn (d : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContinuousOn (polarHomogHopf d g) (Set.Icc (0 : ℝ) 1) := by
  have hgd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hgd2 : Continuous (deriv (deriv g)) := (contDiff_one_iff_deriv.mp hgd1).2
  have hθ : Continuous (fun t : ℝ => 2 * Real.pi * t) := continuous_const.mul continuous_id
  have hre : Continuous (fun t : ℝ => d * (d - 2) * g (2 * Real.pi * t) -
      deriv (deriv g) (2 * Real.pi * t)) :=
    (continuous_const.mul (hg.continuous.comp hθ)).sub (hgd2.comp hθ)
  have him : Continuous (fun t : ℝ => 2 * (d - 1) * deriv g (2 * Real.pi * t)) :=
    continuous_const.mul (hgd1.continuous.comp hθ)
  exact ((Complex.continuous_ofReal.comp hre).sub
    ((Complex.continuous_ofReal.comp him).mul continuous_const)).continuousOn

lemma polarHomogHopf_closed (d : ℝ) {g : ℝ → ℝ} (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ) :
    polarHomogHopf d g 1 = polarHomogHopf d g 0 := by
  unfold polarHomogHopf
  dsimp only
  have hd1 := deriv_periodic_of_periodic hper 0
  have hd2 := deriv_periodic_of_periodic (deriv_periodic_of_periodic hper) 0
  have h0 := hper 0
  simp only [zero_add] at h0 hd1 hd2
  simp [mul_one, mul_zero, h0, hd1, hd2]

/-- Core angle-lift obstruction: the angle lift of `polarHomogHopf d g` (`d ≥ 2`) can never
traverse the lower half-plane clockwise from `2mπ` down to `2mπ - π`. -/
lemma polarHomogHopf_no_lower_crossing {d : ℝ} (hd : 2 ≤ d) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, polarHomogHopf d g t ≠ 0)
    {α : ℝ → ℝ} (hα : IsAngleLift (polarHomogHopf d g) α)
    (m : ℤ) (h0 : (2 * m : ℝ) * Real.pi ≤ α 0)
    (h1 : α 1 ≤ (2 * m : ℝ) * Real.pi - Real.pi) : False := by
  let f := polarHomogHopf d g
  let hi : ℝ := (2 * m : ℝ) * Real.pi
  let lo : ℝ := (2 * m : ℝ) * Real.pi - Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo_lt_hi : lo < hi := by dsimp [lo, hi]; linarith
  let Sb : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | α t ≤ lo }
  have hSb_ne : Sb.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, h1⟩
  have hSb_bdd : BddBelow Sb := ⟨0, fun t ht => ht.1.1⟩
  have hSb_closed : IsClosed Sb := by
    have hpre : Sb = Set.Icc (0 : ℝ) 1 ∩ (fun t => α t) ⁻¹' Set.Iic lo := rfl
    rw [hpre]
    exact hα.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set b : ℝ := sInf Sb
  have hb_mem : b ∈ Sb := hSb_closed.csInf_mem hSb_ne hSb_bdd
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb_mem.1.1 with heq | hlt
    · exfalso
      have := hb_mem.2
      rw [← heq] at this
      linarith
    · exact hlt
  have hα_gt_lo : ∀ t ∈ Set.Ico (0 : ℝ) b, lo < α t := by
    intro t ht
    by_contra hle
    push Not at hle
    have ht_mem : t ∈ Sb := ⟨⟨ht.1, le_trans ht.2.le hb_mem.1.2⟩, hle⟩
    exact absurd (csInf_le hSb_bdd ht_mem) (not_le_of_gt ht.2)
  have hαb : α b = lo := by
    apply le_antisymm hb_mem.2
    have hcont_b : ContinuousWithinAt α (Set.Icc (0 : ℝ) 1) b := hα.1 b hb_mem.1
    have hlim : Filter.Tendsto α (nhdsWithin b (Set.Ico (0 : ℝ) b)) (nhds (α b)) :=
      hcont_b.mono (fun t ht => ⟨ht.1, le_trans ht.2.le hb_mem.1.2⟩)
    have : (nhdsWithin b (Set.Ico (0 : ℝ) b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico hb0.ne]; exact ⟨hb0.le, le_rfl⟩)
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => (hα_gt_lo t ht).le)
  let Sa : Set ℝ := { t ∈ Set.Icc (0 : ℝ) b | hi ≤ α t }
  have hSa_ne : Sa.Nonempty := ⟨0, ⟨le_rfl, hb0.le⟩, h0⟩
  have hSa_bdd : BddAbove Sa := ⟨b, fun t ht => ht.1.2⟩
  have hSa_closed : IsClosed Sa := by
    have hpre : Sa = Set.Icc (0 : ℝ) b ∩ (fun t => α t) ⁻¹' Set.Ici hi := rfl
    rw [hpre]
    have hcont_sub : ContinuousOn α (Set.Icc (0 : ℝ) b) :=
      hα.1.mono (Set.Icc_subset_Icc_right hb_mem.1.2)
    exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set a : ℝ := sSup Sa
  have ha_mem : a ∈ Sa := hSa_closed.csSup_mem hSa_ne hSa_bdd
  have hab : a < b := by
    rcases eq_or_lt_of_le ha_mem.1.2 with heq | hlt
    · exfalso
      have := ha_mem.2
      rw [heq, hαb] at this
      linarith
    · exact hlt
  have hα_lt_hi : ∀ t ∈ Set.Ioc a b, α t < hi := by
    intro t ht
    by_contra hge
    push Not at hge
    have ht_mem : t ∈ Sa := ⟨⟨le_trans ha_mem.1.1 ht.1.le, ht.2⟩, hge⟩
    exact absurd (le_csSup hSa_bdd ht_mem) (not_le_of_gt ht.1)
  have hαa : α a = hi := by
    apply le_antisymm _ ha_mem.2
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_mem.1.1, le_trans ha_mem.1.2 hb_mem.1.2⟩
    have hcont_a : ContinuousWithinAt α (Set.Icc (0 : ℝ) 1) a := hα.1 a ha_Icc
    have hlim : Filter.Tendsto α (nhdsWithin a (Set.Ioc a b)) (nhds (α a)) :=
      hcont_a.mono (fun t ht => ⟨le_trans ha_mem.1.1 ht.1.le, le_trans ht.2 hb_mem.1.2⟩)
    have : (nhdsWithin a (Set.Ioc a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc hab.ne]; exact ⟨le_rfl, hab.le⟩)
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => (hα_lt_hi t ht).le)
  have hre_im : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (f t).re = ‖f t‖ * Real.cos (α t) ∧ (f t).im = ‖f t‖ * Real.sin (α t) := by
    intro t ht
    have hunit := hα.2 t ht
    have hft : f t = (‖f t‖ : ℂ) * Complex.exp ((α t : ℂ) * Complex.I) := by
      rw [hunit]
      unfold unitLoop
      have hn : (‖f t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t ht))
      dsimp only [f] at hn ⊢
      field_simp [hn]
    rw [hft, Complex.exp_mul_I]
    constructor
    · simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp [Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hf_re : ∀ t : ℝ, (f t).re = d * (d - 2) * g (2 * Real.pi * t) - deriv (deriv g) (2 * Real.pi * t) := by
    intro t
    simp [f, polarHomogHopf]
  have hf_im : ∀ t : ℝ, (f t).im = -(2 * (d - 1) * deriv g (2 * Real.pi * t)) := by
    intro t
    simp [f, polarHomogHopf]
  have hdg_pos : ∀ θ ∈ Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b), 0 < deriv g θ := by
    intro θ hθ
    set t : ℝ := θ / (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have ht_eq : 2 * Real.pi * t = θ := mul_div_cancel₀ θ h2pi.ne'
    have ht_Ioo : t ∈ Set.Ioo a b := by
      constructor
      · rw [lt_div_iff₀ h2pi]; linarith [hθ.1]
      · rw [div_lt_iff₀ h2pi]; linarith [hθ.2]
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha_mem.1.1 ht_Ioo.1.le, le_trans ht_Ioo.2.le hb_mem.1.2⟩
    have hlo_t : lo < α t := hα_gt_lo t ⟨ht_Icc.1, ht_Ioo.2⟩
    have hhi_t : α t < hi := hα_lt_hi t ⟨ht_Ioo.1, ht_Ioo.2.le⟩
    have hsin_neg : Real.sin (α t) < 0 := by
      have hshift : Real.sin (α t) = Real.sin (α t - (m : ℝ) * (2 * Real.pi)) := by
        rw [Real.sin_sub_int_mul_two_pi]
      rw [hshift]
      have harg1 : -Real.pi < α t - (m : ℝ) * (2 * Real.pi) := by dsimp [lo] at hlo_t; linarith
      have harg2 : α t - (m : ℝ) * (2 * Real.pi) < 0 := by dsimp [hi] at hhi_t; linarith
      have hpos : 0 < Real.sin (-(α t - (m : ℝ) * (2 * Real.pi))) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_neg] at hpos
      linarith
    have him_eq := (hre_im t ht_Icc).2
    rw [hf_im t, ht_eq] at him_eq
    have hnorm_pos : 0 < ‖f t‖ := norm_pos_iff.mpr (hne t ht_Icc)
    have hneg : -(2 * (d - 1) * deriv g θ) < 0 := by
      rw [him_eq]
      exact mul_neg_of_pos_of_neg hnorm_pos hsin_neg
    nlinarith
  have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_mem.1.1, le_trans ha_mem.1.2 hb_mem.1.2⟩
  have hdg_a : deriv g (2 * Real.pi * a) = 0 := by
    have him_a := (hre_im a ha_Icc).2
    rw [hf_im a, hαa] at him_a
    have hsin0 : Real.sin hi = 0 := by
      have h1 : hi = 0 + (m : ℝ) * (2 * Real.pi) := by dsimp [hi]; ring
      rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [hsin0, mul_zero] at him_a
    have hd1_pos : 0 < 2 * (d - 1) := by linarith
    nlinarith
  have hdg_b : deriv g (2 * Real.pi * b) = 0 := by
    have him_b := (hre_im b hb_mem.1).2
    rw [hf_im b, hαb] at him_b
    have hsin0 : Real.sin lo = 0 := by
      have h1 : lo = -Real.pi + (m : ℝ) * (2 * Real.pi) := by dsimp [lo]; ring
      rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [hsin0, mul_zero] at him_b
    have hd1_pos : 0 < 2 * (d - 1) := by linarith
    nlinarith
  have hre_a_pos : 0 < d * (d - 2) * g (2 * Real.pi * a) - deriv (deriv g) (2 * Real.pi * a) := by
    have hre_a := (hre_im a ha_Icc).1
    rw [hf_re a, hαa] at hre_a
    have hcos1 : Real.cos hi = 1 := by
      have h1 : hi = 0 + (m : ℝ) * (2 * Real.pi) := by dsimp [hi]; ring
      rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [hcos1, mul_one] at hre_a
    rw [hre_a]
    exact norm_pos_iff.mpr (hne a ha_Icc)
  have hre_b_neg : d * (d - 2) * g (2 * Real.pi * b) - deriv (deriv g) (2 * Real.pi * b) < 0 := by
    have hre_b := (hre_im b hb_mem.1).1
    rw [hf_re b, hαb] at hre_b
    have hcos_neg1 : Real.cos lo = -1 := by
      have h1 : lo = -Real.pi + (m : ℝ) * (2 * Real.pi) := by dsimp [lo]; ring
      rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_neg, Real.cos_pi]
    rw [hcos_neg1, mul_neg_one] at hre_b
    rw [hre_b]
    have hnorm_pos : 0 < ‖f b‖ := norm_pos_iff.mpr (hne b hb_mem.1)
    linarith
  have hgd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hddg_a : 0 ≤ deriv (deriv g) (2 * Real.pi * a) := by
    have hda : HasDerivAt (deriv g) (deriv (deriv g) (2 * Real.pi * a)) (2 * Real.pi * a) :=
      (hgd1.differentiable (by decide) (2 * Real.pi * a)).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hda
    have hsub : Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b) ⊆ {2 * Real.pi * a}ᶜ :=
      fun θ hθ h => ne_of_gt hθ.1 h
    have hlim : Filter.Tendsto (slope (deriv g) (2 * Real.pi * a))
        (nhdsWithin (2 * Real.pi * a) (Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b)))
        (nhds (deriv (deriv g) (2 * Real.pi * a))) :=
      hslope.mono_left (nhdsWithin_mono _ hsub)
    have h2pi_lt : 2 * Real.pi * a < 2 * Real.pi * b := by nlinarith
    have : (nhdsWithin (2 * Real.pi * a) (Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo h2pi_lt.ne]; exact ⟨le_rfl, h2pi_lt.le⟩)
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun θ hθ => ?_)
    rw [slope_def_field, hdg_a, sub_zero]
    exact div_nonneg (hdg_pos θ hθ).le (sub_nonneg.mpr hθ.1.le)
  have hddg_b : deriv (deriv g) (2 * Real.pi * b) ≤ 0 := by
    have hdb : HasDerivAt (deriv g) (deriv (deriv g) (2 * Real.pi * b)) (2 * Real.pi * b) :=
      (hgd1.differentiable (by decide) (2 * Real.pi * b)).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hdb
    have hsub : Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b) ⊆ {2 * Real.pi * b}ᶜ :=
      fun θ hθ h => ne_of_lt hθ.2 h
    have hlim : Filter.Tendsto (slope (deriv g) (2 * Real.pi * b))
        (nhdsWithin (2 * Real.pi * b) (Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b)))
        (nhds (deriv (deriv g) (2 * Real.pi * b))) :=
      hslope.mono_left (nhdsWithin_mono _ hsub)
    have h2pi_lt : 2 * Real.pi * a < 2 * Real.pi * b := by nlinarith
    have : (nhdsWithin (2 * Real.pi * b) (Set.Ioo (2 * Real.pi * a) (2 * Real.pi * b))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo h2pi_lt.ne]; exact ⟨h2pi_lt.le, le_rfl⟩)
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun θ hθ => ?_)
    rw [slope_def_field, hdg_b, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hdg_pos θ hθ).le (sub_nonpos.mpr hθ.2.le)
  have hg_lt : g (2 * Real.pi * a) < g (2 * Real.pi * b) := by
    have h2pi_lt : 2 * Real.pi * a < 2 * Real.pi * b := by nlinarith
    have hsm : StrictMonoOn g (Set.Icc (2 * Real.pi * a) (2 * Real.pi * b)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuous.continuousOn
      intro θ hθ
      rw [interior_Icc] at hθ
      exact hdg_pos θ hθ
    exact hsm ⟨le_rfl, h2pi_lt.le⟩ ⟨h2pi_lt.le, le_rfl⟩ h2pi_lt
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · linarith
  · have hcoef : 0 < d * (d - 2) := by nlinarith
    have hga : 0 < g (2 * Real.pi * a) := by nlinarith
    have hgb : g (2 * Real.pi * b) < 0 := by nlinarith
    linarith

/-- For any `C²` `2π`-periodic function `g : ℝ → ℝ` and `d ≥ 2`, if `polarHomogHopf d g`
never vanishes on `[0, 1]`, then its winding number is nonnegative. -/
theorem windingInt_polarHomogHopf_nonneg {d : ℝ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hper : ∀ θ, g (θ + 2 * Real.pi) = g θ)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, polarHomogHopf d g t ≠ 0) :
    0 ≤ windingInt (polarHomogHopf d g) := by
  by_contra hlt
  push Not at hlt
  have hle_neg1 : windingInt (polarHomogHopf d g) ≤ -1 := by omega
  have hcont := polarHomogHopf_continuousOn d hg
  have hcl := polarHomogHopf_closed d hper
  obtain ⟨α, hα⟩ := exists_angleLift hcont hne
  have hdiff := windingInt_spec hcont hne hcl hα
  have hdrop : α 1 - α 0 ≤ -(2 * Real.pi) := by
    have hcast : (windingInt (polarHomogHopf d g) : ℝ) ≤ -1 := by exact_mod_cast hle_neg1
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  let n : ℤ := ⌊α 0 / Real.pi⌋
  have hn_le : (n : ℝ) * Real.pi ≤ α 0 := by
    have := Int.floor_le (α 0 / Real.pi)
    exact (le_div_iff₀ Real.pi_pos).mp this
  have hn_lt : α 0 < ((n : ℝ) + 1) * Real.pi := by
    have := Int.lt_floor_add_one (α 0 / Real.pi)
    exact (div_lt_iff₀ Real.pi_pos).mp this
  rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnr : (n : ℝ) = 2 * (m : ℝ) := by rw [hm]; push_cast; ring
    have h0' : (2 * m : ℝ) * Real.pi ≤ α 0 := by rw [hnr] at hn_le; linarith
    have h1' : α 1 ≤ (2 * m : ℝ) * Real.pi - Real.pi := by rw [hnr] at hn_lt; linarith
    exact polarHomogHopf_no_lower_crossing hd hg hne hα m h0' h1'
  · have hnr : (n : ℝ) = 2 * (m : ℝ) + 1 := by rw [hm]; push_cast; ring
    let β : ℝ → ℝ := fun t => α t - Real.pi
    have hne_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, polarHomogHopf d (fun θ => -g θ) t ≠ 0 := by
      intro t ht
      rw [polarHomogHopf_neg]
      exact neg_ne_zero.mpr (hne t ht)
    have hβ : IsAngleLift (polarHomogHopf d (fun θ => -g θ)) β := by
      refine ⟨hα.1.sub continuousOn_const, fun t ht => ?_⟩
      dsimp [β]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hα.2 t ht, Complex.exp_pi_mul_I,
        div_neg, div_one]
      simp [unitLoop, polarHomogHopf_neg, neg_div]
    have h0' : (2 * m : ℝ) * Real.pi ≤ β 0 := by
      dsimp [β]
      rw [hnr] at hn_le
      linarith
    have h1' : β 1 ≤ (2 * m : ℝ) * Real.pi - Real.pi := by
      dsimp [β]
      rw [hnr] at hn_lt
      linarith
    exact polarHomogHopf_no_lower_crossing hd hg.neg hne_neg hβ m h0' h1'

/-- Euler's first identity for a `C²` positively homogeneous function of degree `d` on `E2`. -/
lemma euler_homog_first {P : E2 → ℝ} {d : ℝ} (hP : ContDiff ℝ 2 P)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x : E2, P (r • x) = r ^ d * P x) (x : E2) :
    fderiv ℝ P x x = d * P x := by
  have h1 : HasDerivAt (fun r : ℝ => P (r • x)) (fderiv ℝ P x x) 1 := by
    have hfd : HasFDerivAt P (fderiv ℝ P ((1 : ℝ) • x)) ((1 : ℝ) • x) :=
      (hP.differentiable (by decide) ((1 : ℝ) • x)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ => r • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hc := hfd.comp_hasDerivAt (1 : ℝ) hline
    rw [one_smul] at hc
    exact hc
  have h2 : HasDerivAt (fun r : ℝ => r ^ d * P x) (d * P x) 1 := by
    have hr : HasDerivAt (fun r : ℝ => r ^ d) (d * (1 : ℝ) ^ (d - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hr.mul_const (P x)
  have hev : (fun r : ℝ => r ^ d * P x) =ᶠ[nhds (1 : ℝ)] (fun r : ℝ => P (r • x)) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact (hhom r hr x).symm
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- Scaling of `fderiv` for a `C²` positively homogeneous function of degree `d` on `E2`. -/
lemma euler_homog_fderiv_smul {P : E2 → ℝ} {d : ℝ} (hP : ContDiff ℝ 2 P)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x : E2, P (r • x) = r ^ d * P x)
    {r : ℝ} (hr : 0 < r) (x v : E2) :
    fderiv ℝ P (r • x) v = r ^ (d - 1) * fderiv ℝ P x v := by
  have hL : HasFDerivAt (fun y : E2 => P (r • y))
      ((fderiv ℝ P (r • x)).comp (r • ContinuousLinearMap.id ℝ E2)) x :=
    (hP.differentiable (by decide) (r • x)).hasFDerivAt.comp x
      (r • ContinuousLinearMap.id ℝ E2).hasFDerivAt
  have hR : HasFDerivAt (fun y : E2 => r ^ d * P y)
      ((r ^ d) • fderiv ℝ P x) x :=
    (hP.differentiable (by decide) x).hasFDerivAt.const_mul (r ^ d)
  have heq : (fun y : E2 => P (r • y)) = fun y : E2 => r ^ d * P y := funext (hhom r hr)
  rw [heq] at hL
  have hfd_eq := hL.unique hR
  have happ := congrArg (fun L : E2 →L[ℝ] ℝ => L v) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at happ
  have hrpow : r ^ d = r * r ^ (d - 1) := by
    rw [Real.rpow_sub hr, Real.rpow_one]
    field_simp [hr.ne']
  rw [hrpow, mul_assoc] at happ
  exact mul_left_cancel₀ hr.ne' happ

/-- Euler's second identity for a `C²` positively homogeneous function of degree `d` on `E2`. -/
lemma euler_homog_second {P : E2 → ℝ} {d : ℝ} (hP : ContDiff ℝ 2 P)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x : E2, P (r • x) = r ^ d * P x) (x v : E2) :
    iteratedFDeriv ℝ 2 P x ![x, v] = (d - 1) * fderiv ℝ P x v := by
  rw [iteratedFDeriv_two_eq_fderiv hP x x v]
  have hdf : DifferentiableAt ℝ (fun y : E2 => fderiv ℝ P y v) ((1 : ℝ) • x) := by
    have h1 := (hP.fderiv_right (m := 1) (by decide)).differentiable (by decide) ((1 : ℝ) • x)
    exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp ((1 : ℝ) • x) h1
  have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ P (r • x) v)
      (fderiv ℝ (fun y => fderiv ℝ P y v) x x) 1 := by
    have hline : HasDerivAt (fun r : ℝ => r • x) x (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hc := hdf.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline
    rw [one_smul] at hc
    exact hc
  have h2 : HasDerivAt (fun r : ℝ => r ^ (d - 1) * fderiv ℝ P x v)
      ((d - 1) * fderiv ℝ P x v) 1 := by
    have hr : HasDerivAt (fun r : ℝ => r ^ (d - 1)) ((d - 1) * (1 : ℝ) ^ ((d - 1) - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    simpa using hr.mul_const (fderiv ℝ P x v)
  have hev : (fun r : ℝ => r ^ (d - 1) * fderiv ℝ P x v) =ᶠ[nhds (1 : ℝ)]
      (fun r : ℝ => fderiv ℝ P (r • x) v) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
    exact (euler_homog_fderiv_smul hP hhom hr x v).symm
  exact (h1.congr_of_eventuallyEq hev).unique h2

/-- Polar identity connecting `complexHessian P` on the unit circle to `polarHomogHopf d g`. -/
theorem complexHessian_polar_eq {P : E2 → ℝ} {d : ℝ} (hP : ContDiff ℝ 2 P)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x : E2, P (r • x) = r ^ d * P x) (t : ℝ) :
    Complex.exp (((2 : ℤ) : ℝ) * (2 * Real.pi) * t * Complex.I) *
        complexHessian P (circleVec (2 * Real.pi * t)) =
      polarHomogHopf d (fun θ => P (circleVec θ)) t := by
  let g : ℝ → ℝ := fun θ => P (circleVec θ)
  set θ : ℝ := 2 * Real.pi * t
  have hg1 : ∀ φ : ℝ, HasDerivAt g (fderiv ℝ P (circleVec φ) (circleTan φ)) φ := fun φ =>
    (hP.differentiable (by decide) (circleVec φ)).hasFDerivAt.comp_hasDerivAt φ
      (hasDerivAt_circleVec φ)
  have hdg : ∀ φ : ℝ, deriv g φ = fderiv ℝ P (circleVec φ) (circleTan φ) :=
    fun φ => (hg1 φ).deriv
  have hddg : deriv (deriv g) θ =
      iteratedFDeriv ℝ 2 P (circleVec θ) ![circleTan θ, circleTan θ] -
        fderiv ℝ P (circleVec θ) (circleVec θ) := by
    have hfd_fun : HasDerivAt (fun φ => fderiv ℝ P (circleVec φ))
        (fderiv ℝ (fderiv ℝ P) (circleVec θ) (circleTan θ)) θ :=
      ((hP.fderiv_right (m := 1) (by decide)).differentiable (by decide) (circleVec θ)).hasFDerivAt.comp_hasDerivAt
        θ (hasDerivAt_circleVec θ)
    have happ : HasDerivAt (fun φ => fderiv ℝ P (circleVec φ) (circleTan φ))
        (fderiv ℝ (fderiv ℝ P) (circleVec θ) (circleTan θ) (circleTan θ) +
          fderiv ℝ P (circleVec θ) (-circleVec θ)) θ :=
      hfd_fun.clm_apply (hasDerivAt_circleTan θ)
    have hdg_eq : deriv g = fun φ => fderiv ℝ P (circleVec φ) (circleTan φ) := funext hdg
    rw [hdg_eq, happ.deriv, map_neg, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have heul1 : fderiv ℝ P (circleVec θ) (circleVec θ) = d * g θ :=
    euler_homog_first hP hhom (circleVec θ)
  have heul2_uu : iteratedFDeriv ℝ 2 P (circleVec θ) ![circleVec θ, circleVec θ] =
      d * (d - 1) * g θ := by
    rw [euler_homog_second hP hhom (circleVec θ) (circleVec θ), heul1]
    ring
  have heul2_uv : iteratedFDeriv ℝ 2 P (circleVec θ) ![circleVec θ, circleTan θ] =
      (d - 1) * deriv g θ := by
    rw [euler_homog_second hP hhom (circleVec θ) (circleTan θ), hdg θ]
  have hsymm : ∀ u v : E2, iteratedFDeriv ℝ 2 P (circleVec θ) ![u, v] =
      iteratedFDeriv ℝ 2 P (circleVec θ) ![v, u] :=
    fun u v => iteratedFDeriv_two_symm hP (circleVec θ) u v
  let B : E2 → E2 → ℝ := fun u v => iteratedFDeriv ℝ 2 P (circleVec θ) ![u, v]
  have hB_addL : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v => by
    simp [B, iteratedFDeriv_two_apply]
  have hB_addR : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ => by
    simp [B, iteratedFDeriv_two_apply]
  have hB_smulL : ∀ c u v, B (c • u) v = c * B u v := fun c u v => by
    simp [B, iteratedFDeriv_two_apply]
  have hB_smulR : ∀ c u v, B u (c • v) = c * B u v := fun c u v => by
    simp [B, iteratedFDeriv_two_apply]
  have hB10 : B (e2 1) (e2 0) = B (e2 0) (e2 1) := hsymm (e2 1) (e2 0)
  have hBuu : B (circleVec θ) (circleVec θ) =
      (Real.cos θ) ^ 2 * B (e2 0) (e2 0) +
      2 * Real.cos θ * Real.sin θ * B (e2 0) (e2 1) +
      (Real.sin θ) ^ 2 * B (e2 1) (e2 1) := by
    simp only [circleVec, hB_addL, hB_addR, hB_smulL, hB_smulR, hB10]
    ring
  have hBvv : B (circleTan θ) (circleTan θ) =
      (Real.sin θ) ^ 2 * B (e2 0) (e2 0) -
      2 * Real.cos θ * Real.sin θ * B (e2 0) (e2 1) +
      (Real.cos θ) ^ 2 * B (e2 1) (e2 1) := by
    simp only [circleTan, hB_addL, hB_addR, hB_smulL, hB_smulR, hB10]
    ring
  have hBuv : B (circleVec θ) (circleTan θ) =
      -(Real.cos θ * Real.sin θ) * (B (e2 0) (e2 0) - B (e2 1) (e2 1)) +
      ((Real.cos θ) ^ 2 - (Real.sin θ) ^ 2) * B (e2 0) (e2 1) := by
    simp only [circleVec, circleTan, hB_addL, hB_addR, hB_smulL, hB_smulR, hB10]
    ring
  have hRe_rot : B (circleVec θ) (circleVec θ) - B (circleTan θ) (circleTan θ) =
      d * (d - 2) * g θ - deriv (deriv g) θ := by
    change iteratedFDeriv ℝ 2 P (circleVec θ) ![circleVec θ, circleVec θ] -
        iteratedFDeriv ℝ 2 P (circleVec θ) ![circleTan θ, circleTan θ] = _
    rw [heul2_uu, hddg, heul1]
    ring
  have hIm_rot : 2 * B (circleVec θ) (circleTan θ) = 2 * (d - 1) * deriv g θ := by
    change 2 * iteratedFDeriv ℝ 2 P (circleVec θ) ![circleVec θ, circleTan θ] = _
    rw [heul2_uv]
    ring
  have hexp_eq : Complex.exp (((2 : ℤ) : ℝ) * (2 * Real.pi) * t * Complex.I) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    congr 1
    simp only [θ]
    push_cast
    ring
  rw [hexp_eq, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [complexHessian, polarHomogHopf, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub]
    have hcos2 : Real.cos (2 * θ) = (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2 := Real.cos_two_mul' θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    change Real.cos (2 * θ) * (B (e2 0) (e2 0) - B (e2 1) (e2 1)) -
        Real.sin (2 * θ) * -(2 * B (e2 0) (e2 1)) =
        d * (d - 2) * g θ - deriv (deriv g) θ
    rw [hcos2, hsin2, ← hRe_rot, hBuu, hBvv]
    ring
  · simp only [complexHessian, polarHomogHopf, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub]
    have hcos2 : Real.cos (2 * θ) = (Real.cos θ) ^ 2 - (Real.sin θ) ^ 2 := Real.cos_two_mul' θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    change Real.cos (2 * θ) * -(2 * B (e2 0) (e2 1)) +
        Real.sin (2 * θ) * (B (e2 0) (e2 0) - B (e2 1) (e2 1)) =
        -(2 * (d - 1) * deriv g θ)
    rw [hcos2, hsin2, ← hIm_rot, hBuv]
    ring

/-- Homogeneous Loewner obstruction: for ANY `C²` positively homogeneous function `P : E2 → ℝ`
of degree `d ≥ 2` whose complex Hessian `complexHessian P` never vanishes on the unit circle,
its winding number around `0` is at least `-2` (in particular, never `-4`). -/
theorem windingInt_complexHessian_homog_ge_neg_two {P : E2 → ℝ} {d : ℝ}
    (hd : 2 ≤ d) (hP : ContDiff ℝ 2 P)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x : E2, P (r • x) = r ^ d * P x)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, complexHessian P (circleVec (2 * Real.pi * t)) ≠ 0) :
    -2 ≤ windingInt (fun t => complexHessian P (circleVec (2 * Real.pi * t))) := by
  let g : ℝ → ℝ := fun θ => P (circleVec θ)
  have hg_diff : ContDiff ℝ 2 g := by
    have hc : ContDiff ℝ 2 circleVec :=
      ((Real.contDiff_cos.of_le le_top).smul contDiff_const).add
        ((Real.contDiff_sin.of_le le_top).smul contDiff_const)
    exact hP.comp hc
  have hg_per : ∀ θ, g (θ + 2 * Real.pi) = g θ := by
    intro θ
    simp [g, circleVec, Real.cos_add_two_pi, Real.sin_add_two_pi]
  let e2loop : ℝ → ℂ := fun t => Complex.exp ((((2 : ℤ) : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)
  let Hloop : ℝ → ℂ := fun t => complexHessian P (circleVec (2 * Real.pi * t))
  have hprod : (fun t => e2loop t * Hloop t) = polarHomogHopf d g := by
    funext t
    have h := complexHessian_polar_eq hP hhom t
    simpa [e2loop, Hloop, g] using h
  have hne_pol : ∀ t ∈ Set.Icc (0 : ℝ) 1, polarHomogHopf d g t ≠ 0 := by
    intro t ht
    rw [← hprod]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hne t ht)
  have he2_cont : ContinuousOn e2loop (Set.Icc (0 : ℝ) 1) := by
    have hc : Continuous e2loop :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    exact hc.continuousOn
  have he2_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, e2loop t ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have he2_cl : e2loop 1 = e2loop 0 := by
    simp only [e2loop, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (exp_real_mul_I_eq_one_iff (((2 : ℤ) : ℝ) * (2 * Real.pi))).mpr ⟨2, rfl⟩
  have hH_cont : ContinuousOn Hloop (Set.Icc (0 : ℝ) 1) := by
    have hcont2 : Continuous (iteratedFDeriv ℝ 2 P) := hP.continuous_iteratedFDeriv (by decide)
    have hcv : Continuous (fun t : ℝ => circleVec (2 * Real.pi * t)) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const)
    have hcomp : ∀ u v : E2, Continuous (fun t : ℝ =>
        iteratedFDeriv ℝ 2 P (circleVec (2 * Real.pi * t)) ![u, v]) := fun u v =>
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![u, v]).continuous).comp
        (hcont2.comp hcv)
    have hre : Continuous (fun t : ℝ =>
        iteratedFDeriv ℝ 2 P (circleVec (2 * Real.pi * t)) ![e2 0, e2 0] -
        iteratedFDeriv ℝ 2 P (circleVec (2 * Real.pi * t)) ![e2 1, e2 1]) :=
      (hcomp (e2 0) (e2 0)).sub (hcomp (e2 1) (e2 1))
    have him : Continuous (fun t : ℝ =>
        2 * iteratedFDeriv ℝ 2 P (circleVec (2 * Real.pi * t)) ![e2 0, e2 1]) :=
      continuous_const.mul (hcomp (e2 0) (e2 1))
    exact ((Complex.continuous_ofReal.comp hre).sub
      ((Complex.continuous_ofReal.comp him).mul continuous_const)).continuousOn
  have hH_cl : Hloop 1 = Hloop 0 := by
    simp [Hloop, circleVec, Real.cos_two_pi, Real.sin_two_pi]
  have hnonneg := windingInt_polarHomogHopf_nonneg hd hg_diff hg_per hne_pol
  rw [← hprod, windingInt_mul he2_cont he2_ne he2_cl hH_cont hne hH_cl,
    windingInt_exp_int 2] at hnonneg
  change -2 ≤ windingInt Hloop
  omega

/-- Exact pointwise differential energy identity for `k = 2` radial harmonics `r² f(-log r) cos(2θ)`:
the `e⁰` mode `A₀ = f'' - 6 f' + 8 f` and the `e^{-4iθ}` mode `A_{-4} = f'' + 2 f'` satisfy
`A₀² - A_{-4}² = d/dt (-8 (f')² + 16 f' f - 48 f²) + 16 (f')² + 64 f²`. -/
theorem radial_harmonic_k2_energy_identity {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (t : ℝ) :
    let f' := deriv f
    let f'' := deriv (deriv f)
    (f'' t - 6 * f' t + 8 * f t) ^ 2 - (f'' t + 2 * f' t) ^ 2 =
      deriv (fun s => -8 * (f' s) ^ 2 + 16 * f' s * f s - 48 * (f s) ^ 2) t +
        16 * (f' t) ^ 2 + 64 * (f t) ^ 2 := by
  intro f' f''
  have hf1 : ContDiff ℝ 2 f' := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd_f : HasDerivAt f (f' t) t := (hf.differentiable (by decide) t).hasDerivAt
  have hd_f' : HasDerivAt f' (f'' t) t := (hf1.differentiable (by decide) t).hasDerivAt
  have h1 : HasDerivAt (fun s => -8 * (f' s) ^ 2) (-8 * (2 * f' t * f'' t)) t := by
    have hp := hd_f'.pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hp.const_mul (-8)
  have h2 : HasDerivAt (fun s => 16 * f' s * f s) (16 * f'' t * f t + 16 * f' t * f' t) t := by
    have hm := (hd_f'.const_mul 16).mul hd_f
    have hfun : ((fun s => 16 * f' s) * f) = fun s => 16 * f' s * f s := rfl
    rw [hfun] at hm
    exact hm
  have h3 : HasDerivAt (fun s => 48 * (f s) ^ 2) (48 * (2 * f t * f' t)) t := by
    have hp := hd_f.pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hp.const_mul 48
  have htot : HasDerivAt (fun s => -8 * (f' s) ^ 2 + 16 * f' s * f s - 48 * (f s) ^ 2)
      ((-8 * (2 * f' t * f'' t) + (16 * f'' t * f t + 16 * f' t * f' t)) -
        48 * (2 * f t * f' t)) t :=
    (h1.add h2).sub h3
  rw [htot.deriv]
  ring

/-! ### Pillar 10: Support function, surjectivity of the Gauss map, strict convexity at K > 0, and C¹ Weingarten equation -/

/-- Support function `h_K(ξ) = sup_{q ∈ K} ⟨q, ξ⟩` of a set `K ⊆ ℝ³`. -/
noncomputable def supportFn (K : Set E3) (ξ : E3) : ℝ :=
  sSup ((fun q : E3 => inner ℝ q ξ) '' K)

lemma supportFn_bddAbove {K : Set E3} (hK_comp : IsCompact K) (ξ : E3) :
    BddAbove ((fun q : E3 => inner ℝ q ξ) '' K) :=
  (hK_comp.image (continuous_id.inner continuous_const)).bddAbove

lemma inner_le_supportFn {K : Set E3} (hK_comp : IsCompact K) {q : E3} (hq : q ∈ K) (ξ : E3) :
    inner ℝ q ξ ≤ supportFn K ξ :=
  le_csSup (supportFn_bddAbove hK_comp ξ) (Set.mem_image_of_mem _ hq)

lemma supportFn_le_iff {K : Set E3} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (ξ : E3) (c : ℝ) :
    supportFn K ξ ≤ c ↔ ∀ q ∈ K, inner ℝ q ξ ≤ c := by
  constructor
  · intro h q hq
    exact le_trans (inner_le_supportFn hK_comp hq ξ) h
  · intro h
    apply csSup_le (hK_ne.image _)
    rintro _ ⟨q, hq, rfl⟩
    exact h q hq

lemma supportFn_attained {K : Set E3} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (ξ : E3) :
    ∃ p ∈ K, inner ℝ p ξ = supportFn K ξ := by
  have himg : IsCompact ((fun q : E3 => inner ℝ q ξ) '' K) :=
    hK_comp.image (continuous_id.inner continuous_const)
  have hmem := himg.sSup_mem (hK_ne.image _)
  rcases hmem with ⟨p, hpK, hp_eq⟩
  exact ⟨p, hpK, hp_eq⟩

lemma supportFn_smul {K : Set E3} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (ξ : E3) :
    supportFn K (t • ξ) = t * supportFn K ξ := by
  apply le_antisymm
  · rw [supportFn_le_iff hK_comp hK_ne]
    intro q hq
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hK_comp hq ξ) ht
  · obtain ⟨p, hpK, hp⟩ := supportFn_attained hK_comp hK_ne ξ
    rw [← hp, ← inner_smul_right]
    exact inner_le_supportFn hK_comp hpK (t • ξ)

lemma supportFn_add_le {K : Set E3} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (ξ η : E3) :
    supportFn K (ξ + η) ≤ supportFn K ξ + supportFn K η := by
  rw [supportFn_le_iff hK_comp hK_ne]
  intro q hq
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hK_comp hq ξ) (inner_le_supportFn hK_comp hq η)

lemma supportFn_pos {K : Set E3} (hK_comp : IsCompact K) (h0 : (0 : E3) ∈ interior K)
    {ξ : E3} (hξ : ξ ≠ 0) :
    0 < supportFn K ξ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let q : E3 := ((r / 2) * ‖ξ‖⁻¹) • ξ
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hq_ball : q ∈ Metric.ball (0 : E3) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    linarith
  have hqK : q ∈ K := interior_subset (hball hq_ball)
  have hpos : 0 < inner ℝ q ξ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
    positivity
  exact lt_of_lt_of_le hpos (inner_le_supportFn hK_comp hqK ξ)

lemma supportFn_outwardNormal {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) :
    supportFn K (outwardNormal hK_comp hK_conv h0 hcharts p) =
      inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) := by
  have hpK : p.1 ∈ K := by have := p.2.1; rwa [hK_comp.isClosed.closure_eq] at this
  apply le_antisymm
  · rw [supportFn_le_iff hK_comp ⟨0, interior_subset h0⟩]
    intro q hq
    have hsup := outwardNormal_supporting hK_comp hK_conv h0 hcharts p hq
    rw [inner_sub_left] at hsup
    linarith
  · exact inner_le_supportFn hK_comp hpK _

lemma supportFn_attained_mem_frontier {K : Set E3} (hK_comp : IsCompact K)
    {ξ p : E3} (hξ : ξ ≠ 0) (hpK : p ∈ K) (hp : inner ℝ p ξ = supportFn K ξ) :
    p ∈ frontier K := by
  refine ⟨subset_closure hpK, ?_⟩
  intro hp_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
  let q : E3 := p + ((r / 2) * ‖ξ‖⁻¹) • ξ
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = ((r / 2) * ‖ξ‖⁻¹) • ξ := by simp [q]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
    linarith
  have hqK : q ∈ K := interior_subset (hball hq_ball)
  have hle := inner_le_supportFn hK_comp hqK ξ
  have hgt : inner ℝ p ξ < inner ℝ q ξ := by
    simp only [q, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq]
    have hpos : 0 < (r / 2) * ‖ξ‖⁻¹ * ‖ξ‖ ^ 2 := by positivity
    linarith
  linarith

/-- If a unit vector `ξ` attains `supportFn K ξ` at `p ∈ frontier K`, then `outwardNormal p = ξ`. -/
theorem outwardNormal_eq_of_supportFn_attained {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {ξ : E3} (hξ : ‖ξ‖ = 1) (p : frontier K)
    (hp : inner ℝ p.1 ξ = supportFn K ξ) :
    outwardNormal hK_comp hK_conv h0 hcharts p = ξ := by
  have hξ_ne : ξ ≠ 0 := by intro hz; rw [hz, norm_zero] at hξ; norm_num at hξ
  have hcp := (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  set h := outwardH hK_comp hK_conv h0 hcharts p
  obtain ⟨hh, hh0, hdf, U, V, hUo, hU0, _, _, hSV⟩ := hcp
  have h_orth : ∀ v : E2, inner ℝ (Φ (embed2 v)) ξ = 0 := by
    intro v
    let g : ℝ → ℝ := fun t => inner ℝ (chartPoint p.1 Φ h (t • v)) ξ
    have hg_max : IsLocalMax g 0 := by
      have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), t • v ∈ U := by
        have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds hU0)
      filter_upwards [hmem] with t ht
      have hq_fr : chartPoint p.1 Φ h (t • v) ∈ frontier K := by
        have hm : chartPoint p.1 Φ h (t • v) ∈ chartPoint p.1 Φ h '' U := Set.mem_image_of_mem _ ht
        rw [← hSV] at hm
        exact hm.1
      have hqK : chartPoint p.1 Φ h (t • v) ∈ K := by
        have := hq_fr.1; rwa [hK_comp.isClosed.closure_eq] at this
      change inner ℝ (chartPoint p.1 Φ h (t • v)) ξ ≤ inner ℝ (chartPoint p.1 Φ h ((0 : ℝ) • v)) ξ
      rw [zero_smul, chartPoint_zero p.1 Φ h hh0, hp]
      exact inner_le_supportFn hK_comp hqK ξ
    have hderiv : HasDerivAt g (inner ℝ (Φ (embed2 v)) ξ) 0 := by
      have hfd1 := hasFDerivAt_chartPoint (p := p.1) (Φ := Φ) (hh.differentiable (by decide) 0)
      have hline : HasDerivAt (fun t : ℝ => t • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hcp_d : HasDerivAt (fun t : ℝ => chartPoint p.1 Φ h (t • v))
          (Φ (embed2 v)) 0 := by
        have hfd0 : HasFDerivAt (chartPoint p.1 Φ h)
            (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h 0).smulRight (e3 2)))
            ((0 : ℝ) • v) := by
          rw [zero_smul]; exact hfd1
        have hc := hfd0.comp_hasDerivAt 0 hline
        have hval : (Φ.toContinuousLinearMap.comp (embed2 + (fderiv ℝ h 0).smulRight (e3 2))) v =
            Φ (embed2 v) := by
          simp [hdf]
        rwa [hval] at hc
      have hlin : HasFDerivAt (fun w : E3 => inner ℝ ξ w)
          (innerSL ℝ ξ) (chartPoint p.1 Φ h ((0 : ℝ) • v)) :=
        (innerSL ℝ ξ).hasFDerivAt
      have hc2 := hlin.comp_hasDerivAt 0 hcp_d
      have hg_eq : (fun t => inner ℝ ξ (chartPoint p.1 Φ h (t • v))) = g := by
        funext t; exact real_inner_comm _ _
      rw [Function.comp_def, hg_eq] at hc2
      simpa [real_inner_comm] using hc2
    have h0' := hg_max.hasDerivAt_eq_zero hderiv
    exact h0'
  have hproj0 : proj2 (Φ.symm ξ) = 0 := by
    ext i
    have h1 := h_orth (e2 i)
    rw [← Φ.symm.inner_map_map, Φ.symm_apply_apply, real_inner_comm] at h1
    have h2 : inner ℝ (Φ.symm ξ) (embed2 (e2 i)) = proj2 (Φ.symm ξ) i := by
      have h0_eq : inner ℝ (e3 2) (embed2 (e2 i)) = 0 := by
        rw [real_inner_comm, inner_embed2_e3_two]
      rw [eq_embed2_add_e3_two (Φ.symm ξ), inner_add_left, inner_smul_left, starRingEnd_apply,
        star_trivial, h0_eq, mul_zero, add_zero, inner_embed2]
      simp only [map_add, map_smul, proj2_embed2, proj2_e3_two, smul_zero, add_zero]
      fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e2_apply]
    simpa [h2] using h1
  set c : ℝ := (Φ.symm ξ) 2
  have hξ_eq : ξ = c • outwardNormal hK_comp hK_conv h0 hcharts p := by
    have h1 : Φ.symm ξ = c • e3 2 := by
      rw [eq_embed2_add_e3_two (Φ.symm ξ), hproj0, map_zero, zero_add]
    have h2 := congrArg Φ h1
    rw [Φ.apply_symm_apply, map_smul] at h2
    exact h2
  have hc_abs : |c| = 1 := by
    have hnorm := congrArg (fun w : E3 => ‖w‖) hξ_eq
    rw [hξ, norm_smul, norm_outwardNormal, mul_one, Real.norm_eq_abs] at hnorm
    exact hnorm.symm
  have hc_pos : 0 < c := by
    have hpos_ξ : 0 < inner ℝ p.1 ξ := by rw [hp]; exact supportFn_pos hK_comp h0 hξ_ne
    have hpos_N : 0 < inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) :=
      inner_pos_outwardNormal hK_comp hK_conv h0 hcharts p
    rw [hξ_eq, inner_smul_right] at hpos_ξ
    nlinarith
  have hc1 : c = 1 := by rwa [abs_of_pos hc_pos] at hc_abs
  rw [hξ_eq, hc1, one_smul]

/-- Surjectivity of the Gauss map `outwardNormal : frontier K → S²`. -/
theorem outwardNormal_surjective {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {ξ : E3} (hξ : ‖ξ‖ = 1) :
    ∃ p : frontier K, outwardNormal hK_comp hK_conv h0 hcharts p = ξ := by
  have hξ_ne : ξ ≠ 0 := by intro hz; rw [hz, norm_zero] at hξ; norm_num at hξ
  obtain ⟨p, hpK, hp⟩ := supportFn_attained hK_comp ⟨0, interior_subset h0⟩ ξ
  have hp_fr : p ∈ frontier K := supportFn_attained_mem_frontier hK_comp hξ_ne hpK hp
  exact ⟨⟨p, hp_fr⟩, outwardNormal_eq_of_supportFn_attained hK_comp hK_conv h0 hcharts hξ ⟨p, hp_fr⟩ hp⟩

/-- Complete any unit tangent vector `b₁ ∈ N(p)ᗮ` to an orthonormal tangent basis `(b₁, b₂)`. -/
lemma exists_orthonormal_tangent_completion {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (p : frontier K) {b₁ : E3} (hb₁ : ‖b₁‖ = 1)
    (hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    ∃ b₂ : E3, ‖b₂‖ = 1 ∧ inner ℝ b₁ b₂ = 0 ∧
      inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
  let w : E2 := proj2 (Φ.symm b₁)
  have hcoord2 : (Φ.symm b₁) 2 = 0 := by
    have h1 : inner ℝ (Φ.symm b₁) (e3 2) = 0 := by
      rw [← Φ.inner_map_map, Φ.apply_symm_apply]
      exact hb₁N
    rwa [inner_e3] at h1
  have hb₁_eq : b₁ = Φ (embed2 w) := by
    have h1 : Φ.symm b₁ = embed2 w := by
      rw [eq_embed2_add_e3_two (Φ.symm b₁), hcoord2, zero_smul, add_zero]
    have h2 := congrArg Φ h1
    rwa [Φ.apply_symm_apply] at h2
  have hw_norm : ‖w‖ = 1 := by
    rw [← norm_embed2 w, ← Φ.norm_map, ← hb₁_eq, hb₁]
  let w' : E2 := (-w 1) • e2 0 + (w 0) • e2 1
  have hw'_norm : ‖w'‖ = 1 := by
    have hsq : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [w', EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_apply, ite_true]
      norm_num
      ring
    rw [hw_norm, one_pow] at hsq
    nlinarith [norm_nonneg w']
  have hww' : inner ℝ w w' = 0 := by
    simp only [w', EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_apply, ite_true]
    norm_num
    ring
  refine ⟨Φ (embed2 w'), ?_, ?_, ?_⟩
  · rw [Φ.norm_map, norm_embed2, hw'_norm]
  · rw [hb₁_eq, Φ.inner_map_map, inner_embed2, hww']
  · change inner ℝ (Φ (embed2 w')) (Φ (e3 2)) = 0
    rw [Φ.inner_map_map, inner_embed2_e3_two]

/-- At a point with strictly positive Gauss curvature, `secondFF` is strictly positive definite on
the tangent plane `N(p)ᗮ`. -/
theorem secondFF_pos_of_gaussCurv_pos {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p : frontier K} (hKpos : 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {v : E3} (hv : v ≠ 0) (hvN : inner ℝ v (outwardNormal hK_comp hK_conv h0 hcharts p) = 0) :
    0 < secondFF hK_comp hK_conv h0 hcharts p v v := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let b₁ : E3 := ‖v‖⁻¹ • v
  have hb₁ : ‖b₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
  have hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hvN, mul_zero]
  obtain ⟨b₂, hb₂, hb₁₂, hb₂N⟩ :=
    exists_orthonormal_tangent_completion hK_comp hK_conv h0 hcharts p hb₁ hb₁N
  rw [gaussCurv_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N] at hKpos
  have h1 := secondFF_nonneg hK_comp hK_conv h0 hcharts p b₁
  have h2 := secondFF_nonneg hK_comp hK_conv h0 hcharts p b₂
  have hb₁_pos : 0 < secondFF hK_comp hK_conv h0 hcharts p b₁ b₁ := by
    nlinarith [sq_nonneg (secondFF hK_comp hK_conv h0 hcharts p b₁ b₂)]
  have hv_eq : v = ‖v‖ • b₁ := by
    simp only [b₁, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  rw [hv_eq, secondFF_smul_left, secondFF_smul_right]
  positivity

/-- At any point `p ∈ frontier K` with strictly positive Gauss curvature, `p` is the unique
exposed point of `K` in direction `outwardNormal p`. -/
theorem exposed_of_gaussCurv_pos {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p : frontier K} (hKpos : 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {q : E3} (hqK : q ∈ K) (hqp : q ≠ p.1) :
    inner ℝ q (outwardNormal hK_comp hK_conv h0 hcharts p) <
      inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) := by
  have hle := outwardNormal_supporting hK_comp hK_conv h0 hcharts p hqK
  rw [inner_sub_left] at hle
  rcases lt_or_eq_of_le (sub_nonpos.mp hle) with hlt | heq
  · exact hlt
  · exfalso
    set N := outwardNormal hK_comp hK_conv h0 hcharts p
    have hN_ne : N ≠ 0 := by
      intro hz
      have hnorm : ‖N‖ = 1 := norm_outwardNormal hK_comp hK_conv h0 hcharts p
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    let w : E3 := q - p.1
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hqp
    have hwN : inner ℝ w N = 0 := by
      simp [w, inner_sub_left, heq]
    have hBpos : 0 < secondFF hK_comp hK_conv h0 hcharts p w w :=
      secondFF_pos_of_gaussCurv_pos hK_comp hK_conv h0 hcharts hKpos hw_ne hwN
    have hcp := (outwardChart_spec hK_comp hK_conv h0 hcharts p).1
    set Φ := outwardPhi hK_comp hK_conv h0 hcharts p
    set h := outwardH hK_comp hK_conv h0 hcharts p
    obtain ⟨hh, hh0, hdf, U, V, hUo, hU0, hVo, hpV, hSV⟩ := hcp
    let v : E2 := proj2 (Φ.symm w)
    have hw_coord2 : (Φ.symm w) 2 = 0 := by
      have h1 : inner ℝ (Φ.symm w) (e3 2) = 0 := by
        rw [← Φ.inner_map_map, Φ.apply_symm_apply]
        exact hwN
      rwa [inner_e3] at h1
    have hw_eq : w = Φ (embed2 v) := by
      have h1 : Φ.symm w = embed2 v := by
        rw [eq_embed2_add_e3_two (Φ.symm w), hw_coord2, zero_smul, add_zero]
      have h2 := congrArg Φ h1
      rwa [Φ.apply_symm_apply] at h2
    have hline_zero : ∃ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) ε, h (t • v) = 0 := by
      have hc : Continuous (fun t : ℝ => p.1 + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmemV : ∀ᶠ t : ℝ in nhds (0 : ℝ), p.1 + t • w ∈ V :=
        hc.continuousAt.preimage_mem_nhds (by simpa using hVo.mem_nhds hpV)
      obtain ⟨δ, hδ, hballV⟩ := Metric.eventually_nhds_iff.mp hmemV
      let ε : ℝ := min 1 (δ / 2)
      have hε : 0 < ε := lt_min zero_lt_one (half_pos hδ)
      refine ⟨ε, hε, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := le_trans ht.2 (min_le_left _ _)
      have hpK : p.1 ∈ K := by have := p.2.1; rwa [hK_comp.isClosed.closure_eq] at this
      have hptK : p.1 + t • w ∈ K := by
        have hconv := hK_conv hpK hqK (sub_nonneg.mpr ht1) ht0 (by ring)
        have heq_pt : (1 - t) • p.1 + t • q = p.1 + t • w := by
          simp only [w, sub_smul, one_smul, smul_sub]
          abel
        rwa [heq_pt] at hconv
      have hpt_supp : inner ℝ (p.1 + t • w) N = supportFn K N := by
        rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial, hwN, mul_zero,
          add_zero, supportFn_outwardNormal]
      have hpt_fr : p.1 + t • w ∈ frontier K :=
        supportFn_attained_mem_frontier hK_comp hN_ne hptK hpt_supp
      have hpt_V : p.1 + t • w ∈ V := by
        apply hballV
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        linarith [ht.2, min_le_right (1 : ℝ) (δ / 2)]
      have hmem_img : p.1 + t • w ∈ chartPoint p.1 Φ h '' U := by
        rw [← hSV]; exact ⟨hpt_fr, hpt_V⟩
      obtain ⟨y, _, hy⟩ := hmem_img
      have hy_eq : y = t • v := by
        have h1 := proj2_symm_chartPoint p.1 Φ h y
        rw [hy] at h1
        have h2 : Φ.symm (p.1 + t • w - p.1) = embed2 (t • v) := by
          rw [add_sub_cancel_left, hw_eq, map_smul, Φ.symm_apply_apply, map_smul]
        rw [h2, proj2_embed2] at h1
        exact h1.symm
      have hcoord := coord2_symm_chartPoint p.1 Φ h y
      rw [hy, hy_eq, add_sub_cancel_left, hw_eq, map_smul, Φ.symm_apply_apply,
        PiLp.smul_apply, smul_eq_mul, embed2_apply_two, mul_zero] at hcoord
      exact hcoord.symm
    obtain ⟨ε, hε, hzero⟩ := hline_zero
    let g : ℝ → ℝ := fun t => h (t • v)
    have hg_diff : ContDiff ℝ 2 g :=
      hh.comp (contDiff_id.smul contDiff_const)
    have hg_deriv1 : ∀ t : ℝ, HasDerivAt g (fderiv ℝ h (t • v) v) t := fun t => by
      have hline : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      exact (hh.differentiable (by decide) (t • v)).hasFDerivAt.comp_hasDerivAt t hline
    have hdg_zero : ∀ t ∈ Set.Ioo (0 : ℝ) ε, deriv g t = 0 := by
      intro t ht
      have hev : g =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hzero s ⟨hs.1.le, hs.2.le⟩
      have hd0 : HasDerivAt g 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
      exact hd0.deriv
    have hdg0 : deriv g 0 = 0 := by
      rw [(hg_deriv1 0).deriv, zero_smul, hdf]
      simp
    have hddg_eq : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 h 0 ![v, v] := by
      have hfd_eq : deriv g = fun t => fderiv ℝ h (t • v) v := funext (fun t => (hg_deriv1 t).deriv)
      rw [hfd_eq, iteratedFDeriv_two_eq_fderiv hh 0 v v]
      have hdf_v : DifferentiableAt ℝ (fun y : E2 => fderiv ℝ h y v) ((0 : ℝ) • v) := by
        have h1 := (hh.fderiv_right (m := 1) (by decide)).differentiable (by decide) ((0 : ℝ) • v)
        exact (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp ((0 : ℝ) • v) h1
      have hline : HasDerivAt (fun s : ℝ => s • v) v (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hc := hdf_v.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
      rw [zero_smul] at hc
      exact hc.deriv
    have hddg_zero : deriv (deriv g) 0 = 0 := by
      have hgd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg_diff).2.2
      have hda : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
        (hgd1.differentiable (by decide) 0).hasDerivAt
      have hslope := hasDerivAt_iff_tendsto_slope.mp hda
      have hsub : Set.Ioo (0 : ℝ) ε ⊆ {(0 : ℝ)}ᶜ := fun s hs h => ne_of_gt hs.1 h
      have hlim : Filter.Tendsto (slope (deriv g) 0)
          (nhdsWithin 0 (Set.Ioo (0 : ℝ) ε)) (nhds (deriv (deriv g) 0)) :=
        hslope.mono_left (nhdsWithin_mono _ hsub)
      have hlim0 : Filter.Tendsto (slope (deriv g) 0)
          (nhdsWithin 0 (Set.Ioo (0 : ℝ) ε)) (nhds 0) := by
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
        rw [slope_def_field, hdg_zero s hs, hdg0, sub_self, zero_div]
      have : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) ε)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩)
      exact tendsto_nhds_unique hlim hlim0
    have hB_eq : secondFF hK_comp hK_conv h0 hcharts p w w =
        -iteratedFDeriv ℝ 2 h 0 ![v, v] := by
      unfold secondFF
      simp [Φ, h, v]
    linarith

/-- At a point with strictly positive Gauss curvature, the Gauss map fiber is a singleton. -/
theorem outwardNormal_eq_imp_eq_of_gaussCurv_pos {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    {p q : frontier K} (hKpos : 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (hNeq : outwardNormal hK_comp hK_conv h0 hcharts q =
      outwardNormal hK_comp hK_conv h0 hcharts p) :
    q = p := by
  by_contra hne
  have hqp : q.1 ≠ p.1 := fun h => hne (Subtype.ext h)
  have hqK : q.1 ∈ K := by have := q.2.1; rwa [hK_comp.isClosed.closure_eq] at this
  have hlt := exposed_of_gaussCurv_pos hK_comp hK_conv h0 hcharts hKpos hqK hqp
  have heq : inner ℝ q.1 (outwardNormal hK_comp hK_conv h0 hcharts p) =
      inner ℝ p.1 (outwardNormal hK_comp hK_conv h0 hcharts p) := by
    rw [← hNeq, ← supportFn_outwardNormal hK_comp hK_conv h0 hcharts q, hNeq,
      supportFn_outwardNormal hK_comp hK_conv h0 hcharts p]
  linarith

/-- `gradH h` is `C¹` whenever `h` is `C²`. -/
lemma contDiff_gradH {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) : ContDiff ℝ 1 (gradH h) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (m := 1) (by decide)
  exact (((ContinuousLinearMap.apply ℝ ℝ (e2 0)).contDiff.comp hfd).smul contDiff_const).add
    (((ContinuousLinearMap.apply ℝ ℝ (e2 1)).contDiff.comp hfd).smul contDiff_const)

/-- `chartRawNormal Φ h` is `C¹` whenever `h` is `C²`. -/
lemma contDiff_chartRawNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (chartRawNormal Φ h) :=
  Φ.toContinuousLinearMap.contDiff.comp
    (contDiff_const.sub (embed2.contDiff.comp (contDiff_gradH hh)))

/-- `chartUnitNormal Φ h` is `C¹` whenever `h` is `C²`. -/
theorem contDiff_chartUnitNormal (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (chartUnitNormal Φ h) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hraw : ContDiffAt ℝ 1 (chartRawNormal Φ h) x :=
    (contDiff_chartRawNormal Φ hh).contDiffAt
  have hne : chartRawNormal Φ h x ≠ 0 := chartRawNormal_ne_zero Φ h x
  have hnorm : ContDiffAt ℝ 1 (fun y => ‖chartRawNormal Φ h y‖) x :=
    hraw.norm ℝ hne
  have hinv : ContDiffAt ℝ 1 (fun y => ‖chartRawNormal Φ h y‖⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hne)
  exact hinv.smul hraw

/-- Weingarten equation at the basepoint of an outward `GraphChart`:
`⟨d(chartUnitNormal)_0(v), Φ(embed2 u)⟩ = -D²h(0)(v, u)`. -/
theorem weingarten_chartUnitNormal_zero (Φ : E3 ≃ₗᵢ[ℝ] E3) {h : E2 → ℝ}
    (hh : ContDiff ℝ 2 h) (hdf : fderiv ℝ h 0 = 0) (v u : E2) :
    inner ℝ (fderiv ℝ (chartUnitNormal Φ h) 0 v) (Φ (embed2 u)) =
      -iteratedFDeriv ℝ 2 h 0 ![v, u] := by
  have hgrad0 : gradH h 0 = 0 := by simp [gradH, hdf]
  have hraw0 : chartRawNormal Φ h 0 = Φ (e3 2) := by simp [chartRawNormal, hgrad0]
  have hnorm0 : ‖chartRawNormal Φ h 0‖ = 1 := by rw [hraw0, Φ.norm_map, norm_e3]
  have hraw_d : HasFDerivAt (chartRawNormal Φ h)
      (Φ.toContinuousLinearMap.comp (-(embed2.comp (fderiv ℝ (gradH h) 0)))) 0 := by
    have hg_d := ((contDiff_gradH hh).differentiable (by decide) 0).hasFDerivAt
    have h1 : HasFDerivAt (fun x => e3 2 - embed2 (gradH h x))
        (-(embed2.comp (fderiv ℝ (gradH h) 0))) 0 := by
      have hs := (hasFDerivAt_const (e3 2) (0 : E2)).sub (embed2.hasFDerivAt.comp 0 hg_d)
      rw [zero_sub] at hs
      exact hs
    exact Φ.toContinuousLinearMap.hasFDerivAt.comp 0 h1
  have hnorm_inv_d : DifferentiableAt ℝ (fun x => ‖chartRawNormal Φ h x‖⁻¹) 0 := by
    have hraw_at : ContDiffAt ℝ 1 (chartRawNormal Φ h) 0 := (contDiff_chartRawNormal Φ hh).contDiffAt
    have hne := chartRawNormal_ne_zero Φ h 0
    exact ((hraw_at.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).differentiableAt (by decide)
  have hunit_d : HasFDerivAt (chartUnitNormal Φ h)
      (‖chartRawNormal Φ h 0‖⁻¹ •
        (Φ.toContinuousLinearMap.comp (-(embed2.comp (fderiv ℝ (gradH h) 0)))) +
        (fderiv ℝ (fun x => ‖chartRawNormal Φ h x‖⁻¹) 0).smulRight (chartRawNormal Φ h 0)) 0 :=
    hnorm_inv_d.hasFDerivAt.smul hraw_d
  have hfd_unit : fderiv ℝ (chartUnitNormal Φ h) 0 v =
      -(Φ (embed2 (fderiv ℝ (gradH h) 0 v))) +
        (fderiv ℝ (fun x => ‖chartRawNormal Φ h x‖⁻¹) 0 v) • Φ (e3 2) := by
    rw [hunit_d.fderiv]
    simp [hraw0, norm_e3]
  have he3u : inner ℝ (e3 2) (embed2 u) = 0 := by
    rw [real_inner_comm, inner_embed2_e3_two]
  rw [hfd_unit, inner_add_left, inner_neg_left, inner_smul_left, starRingEnd_apply, star_trivial,
    Φ.inner_map_map, Φ.inner_map_map, he3u, mul_zero, add_zero, inner_embed2]
  have hinner_grad : inner ℝ (fderiv ℝ (gradH h) 0 v) u = iteratedFDeriv ℝ 2 h 0 ![v, u] := by
    rw [iteratedFDeriv_two_eq_fderiv hh 0 v u]
    have h1 : (fun x : E2 => inner ℝ u (gradH h x)) = fun x : E2 => fderiv ℝ h x u :=
      funext (fun x => by rw [real_inner_comm, inner_gradH])
    have hL : HasFDerivAt (fun x : E2 => inner ℝ u (gradH h x))
        ((innerSL ℝ u).comp (fderiv ℝ (gradH h) 0)) 0 :=
      (innerSL ℝ u).hasFDerivAt.comp 0
        ((contDiff_gradH hh).differentiable (by decide) 0).hasFDerivAt
    have hR : HasFDerivAt (fun x : E2 => fderiv ℝ h x u)
        (fderiv ℝ (fun x : E2 => fderiv ℝ h x u) 0) 0 := by
      have hd := (hh.fderiv_right (m := 1) (by decide)).differentiable (by decide) 0
      exact ((ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp 0 hd).hasFDerivAt
    rw [h1] at hL
    have heq := congrArg (fun L : E2 →L[ℝ] ℝ => L v) (hL.unique hR)
    simpa [real_inner_comm] using heq
  rw [hinner_grad]


/-! ### Pillar 11: Global K > 0 inverse Gauss map, C² support function, and exact stereographic Hopf identity -/

/-- For a strictly convex (`K > 0`) compact `C²` body with `0 ∈ interior K`,
the Gauss map `outwardNormal : frontier K → S²` is a global homeomorphism. -/
noncomputable def gaussHomeo {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p) :
    (frontier K) ≃ₜ Metric.sphere (0 : E3) 1 := by
  haveI : CompactSpace (frontier K) :=
    isCompact_iff_compactSpace.mp (hK_comp.of_isClosed_subset isClosed_frontier
      (by rw [frontier, hK_comp.isClosed.closure_eq]; exact Set.sdiff_subset))
  let toFun : frontier K → Metric.sphere (0 : E3) 1 := fun p =>
    ⟨outwardNormal hK_comp hK_conv h0 hcharts p, by simp [norm_outwardNormal]⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · intro p q hpq
      have hNeq : outwardNormal hK_comp hK_conv h0 hcharts p =
          outwardNormal hK_comp hK_conv h0 hcharts q := congrArg Subtype.val hpq
      exact outwardNormal_eq_imp_eq_of_gaussCurv_pos hK_comp hK_conv h0 hcharts (hKpos q) hNeq
    · intro u
      have hu : ‖u.1‖ = 1 := by simp
      obtain ⟨p, hp⟩ := outwardNormal_surjective hK_comp hK_conv h0 hcharts hu
      exact ⟨p, Subtype.ext hp⟩
  have hcont : Continuous toFun :=
    (continuous_outwardNormal hK_comp hK_conv h0 hcharts).subtype_mk _
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun hbij)

lemma gaussHomeo_apply {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (p : frontier K) :
    (gaussHomeo hK_comp hK_conv h0 hcharts hKpos p : E3) =
      outwardNormal hK_comp hK_conv h0 hcharts p := rfl

/-- Zero-homogeneous inverse Gauss map `invGauss ξ ∈ frontier K` for `ξ ≠ 0` (and `0` at `0`). -/
noncomputable def invGauss {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (ξ : E3) : E3 :=
  if hξ : ξ = 0 then 0
  else ((gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm
    ⟨‖ξ‖⁻¹ • ξ, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]⟩).1

lemma invGauss_mem_frontier {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    invGauss hK_comp hK_conv h0 hcharts hKpos ξ ∈ frontier K := by
  simp only [invGauss, dif_neg hξ]
  exact Subtype.prop _

lemma invGauss_mem_K {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    invGauss hK_comp hK_conv h0 hcharts hKpos ξ ∈ K := by
  have hfr := (invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ).1
  rwa [hK_comp.isClosed.closure_eq] at hfr

lemma outwardNormal_invGauss {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    outwardNormal hK_comp hK_conv h0 hcharts
      ⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ,
        invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ⟩ =
      ‖ξ‖⁻¹ • ξ := by
  let u : Metric.sphere (0 : E3) 1 := ⟨‖ξ‖⁻¹ • ξ, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]⟩
  have heq : (⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ,
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ⟩ : frontier K) =
      (gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm u := by
    ext1
    simp [invGauss, dif_neg hξ, u]
  rw [heq, ← gaussHomeo_apply hK_comp hK_conv h0 hcharts hKpos,
    Homeomorph.apply_symm_apply]

lemma invGauss_smul_pos {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {t : ℝ} (ht : 0 < t) {ξ : E3} (hξ : ξ ≠ 0) :
    invGauss hK_comp hK_conv h0 hcharts hKpos (t • ξ) =
      invGauss hK_comp hK_conv h0 hcharts hKpos ξ := by
  have htξ : t • ξ ≠ 0 := smul_ne_zero ht.ne' hξ
  simp only [invGauss, dif_neg htξ, dif_neg hξ]
  congr 2
  ext1
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]
  congr 1
  field_simp [ht.ne']

lemma inner_invGauss_eq_supportFn {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    inner ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos ξ) ξ = supportFn K ξ := by
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ⟩
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = ‖ξ‖⁻¹ • ξ :=
    outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hξ
  have hsup := supportFn_outwardNormal hK_comp hK_conv h0 hcharts p
  rw [hNp, supportFn_smul hK_comp ⟨0, interior_subset h0⟩ (inv_nonneg.mpr (norm_nonneg ξ)) ξ,
    inner_smul_right] at hsup
  have hnorm_ne : ‖ξ‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hξ)
  exact mul_left_cancel₀ hnorm_ne hsup.symm

lemma continuousAt_invGauss {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    ContinuousAt (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ := by
  let g : E3 → E3 := fun η =>
    if hη : η = 0 then 0
    else ((gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm
      ⟨‖η‖⁻¹ • η, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]⟩).1
  change ContinuousAt g ξ
  have hcont_norm_smul : ContinuousAt (fun η : E3 => ‖η‖⁻¹ • η) ξ :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hξ)).smul continuousAt_id
  have hopen : IsOpen ({(0 : E3)}ᶜ : Set E3) := isOpen_compl_singleton
  have hev : ∀ᶠ η in nhds ξ, η ≠ 0 := hopen.mem_nhds hξ
  let f : ({(0 : E3)}ᶜ : Set E3) → Metric.sphere (0 : E3) 1 := fun η =>
    ⟨‖η.1‖⁻¹ • η.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr η.2)]⟩
  have hf_cont : Continuous f := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).inv₀
      (fun η => norm_ne_zero_iff.mpr η.2)).smul continuous_subtype_val
  have hcomp : Continuous (fun η : ({(0 : E3)}ᶜ : Set E3) =>
      ((gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm (f η)).1) :=
    continuous_subtype_val.comp
      ((gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm.continuous.comp hf_cont)
  have hξ_mem : ξ ∈ ({(0 : E3)}ᶜ : Set E3) := hξ
  have hca : ContinuousWithinAt g ({(0 : E3)}ᶜ) ξ := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hξ_mem]
    have heq : ({(0 : E3)}ᶜ : Set E3).domRestrict g = fun η : ({(0 : E3)}ᶜ : Set E3) =>
        ((gaussHomeo hK_comp hK_conv h0 hcharts hKpos).symm (f η)).1 := by
      funext η
      have hne : (η : E3) ≠ 0 := η.2
      simp [Set.domRestrict, g, dif_neg hne, f]
    rw [heq]
    exact hcomp.continuousAt
  exact hca.continuousAt (hopen.mem_nhds hξ_mem)

/-- First Fréchet derivative of the support function at every `ξ ≠ 0`:
`d(supportFn K)_ξ(v) = ⟨invGauss ξ, v⟩`. -/
theorem hasFDerivAt_supportFn {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ : E3} (hξ : ξ ≠ 0) :
    HasFDerivAt (supportFn K) (innerSL ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos ξ)) ξ := by
  let p := invGauss hK_comp hK_conv h0 hcharts hKpos
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcont_p : ContinuousAt p ξ := continuousAt_invGauss hK_comp hK_conv h0 hcharts hKpos hξ
  have h1 : ∀ᶠ h : E3 in nhds (0 : E3), ‖p (ξ + h) - p ξ‖ ≤ c := by
    have hadd : Filter.Tendsto (fun h : E3 => ξ + h) (nhds (0 : E3)) (nhds ξ) := by
      have hc : ContinuousAt (fun h : E3 => ξ + h) 0 := continuousAt_const.add continuousAt_id
      simpa using hc.tendsto
    have hlim : Filter.Tendsto (fun h : E3 => p (ξ + h)) (nhds 0) (nhds (p ξ)) :=
      hcont_p.tendsto.comp hadd
    have hball := hlim (Metric.closedBall_mem_nhds (p ξ) hc)
    filter_upwards [hball] with h hh
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have h2 : ∀ᶠ h : E3 in nhds (0 : E3), ξ + h ≠ 0 := by
    have hadd : Filter.Tendsto (fun h : E3 => ξ + h) (nhds (0 : E3)) (nhds ξ) := by
      have hc : ContinuousAt (fun h : E3 => ξ + h) 0 := continuousAt_const.add continuousAt_id
      simpa using hc.tendsto
    exact hadd (isOpen_compl_singleton.mem_nhds (show ξ ∈ ({(0 : E3)}ᶜ : Set E3) from hξ))
  filter_upwards [h1, h2] with h hh1 hh2
  have hpξK : p ξ ∈ K := invGauss_mem_K hK_comp hK_conv h0 hcharts hKpos hξ
  have hpηK : p (ξ + h) ∈ K := invGauss_mem_K hK_comp hK_conv h0 hcharts hKpos hh2
  have hsξ : supportFn K ξ = inner ℝ (p ξ) ξ :=
    (inner_invGauss_eq_supportFn hK_comp hK_conv h0 hcharts hKpos hξ).symm
  have hsη : supportFn K (ξ + h) = inner ℝ (p (ξ + h)) (ξ + h) :=
    (inner_invGauss_eq_supportFn hK_comp hK_conv h0 hcharts hKpos hh2).symm
  have hlow : 0 ≤ supportFn K (ξ + h) - supportFn K ξ - (innerSL ℝ (p ξ)) h := by
    change 0 ≤ supportFn K (ξ + h) - supportFn K ξ - inner ℝ (p ξ) h
    have hle := inner_le_supportFn hK_comp hpξK (ξ + h)
    rw [inner_add_right] at hle
    linarith [hsξ]
  have hup : supportFn K (ξ + h) - supportFn K ξ - (innerSL ℝ (p ξ)) h ≤
      inner ℝ (p (ξ + h) - p ξ) h := by
    change supportFn K (ξ + h) - supportFn K ξ - inner ℝ (p ξ) h ≤ inner ℝ (p (ξ + h) - p ξ) h
    have hle := inner_le_supportFn hK_comp hpηK ξ
    rw [hsη, inner_add_right, inner_sub_left]
    linarith
  have hcs : inner ℝ (p (ξ + h) - p ξ) h ≤ ‖p (ξ + h) - p ξ‖ * ‖h‖ :=
    real_inner_le_norm _ _
  rw [Real.norm_of_nonneg hlow]
  calc supportFn K (ξ + h) - supportFn K ξ - (innerSL ℝ (p ξ)) h
      ≤ ‖p (ξ + h) - p ξ‖ * ‖h‖ := le_trans hup hcs
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh1 (norm_nonneg h)

/-- Helper: two unit vectors in `E3` with equal `proj2` and strictly positive 3rd coordinate are equal. -/
lemma eq_of_norm_one_proj2_eq_coord2_pos {u v : E3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hproj : proj2 u = proj2 v)
    (hu2 : 0 < u 2) (hv2 : 0 < v 2) : u = v := by
  have hu0 : u 0 = v 0 := by simpa using congrArg (fun x : E2 => x 0) hproj
  have hu1 : u 1 = v 1 := by simpa using congrArg (fun x : E2 => x 1) hproj
  have hsq_u : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hu
    rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three] at h
    simp only [star_trivial] at h
    linarith
  have hsq_v : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hv
    rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three] at h
    simp only [star_trivial] at h
    linarith
  have hu2_eq : u 2 = v 2 := by
    have hsq : (u 2) ^ 2 = (v 2) ^ 2 := by rw [hu0, hu1] at hsq_u; linarith
    have hmul : (u 2 - v 2) * (u 2 + v 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  ext i
  fin_cases i
  · exact hu0
  · exact hu1
  · exact hu2_eq

/-- Local `C¹` regularity and exact Weingarten-inverse derivative of `invGauss` at every `ξ₀ ≠ 0`. -/
theorem contDiffAt_invGauss_and_weingarten {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ₀ : E3} (hξ₀ : ξ₀ ≠ 0) :
    ContDiffAt ℝ 1 (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ ∧
    (∀ w : E3, inner ℝ (fderiv ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ w) ξ₀ = 0) ∧
    (‖ξ₀‖ = 1 → ∀ w v : E3, inner ℝ w ξ₀ = 0 → inner ℝ v ξ₀ = 0 →
      secondFF hK_comp hK_conv h0 hcharts
        ⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ₀,
          invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ₀⟩
        (fderiv ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ w) v = inner ℝ w v) := by
  let p₀ : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ₀,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ₀⟩
  have hNp₀ : outwardNormal hK_comp hK_conv h0 hcharts p₀ = ‖ξ₀‖⁻¹ • ξ₀ :=
    outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hξ₀
  have hcp := (outwardChart_spec hK_comp hK_conv h0 hcharts p₀).1
  have hpos₀ := (outwardChart_spec hK_comp hK_conv h0 hcharts p₀).2
  set Φ := outwardPhi hK_comp hK_conv h0 hcharts p₀
  set h := outwardH hK_comp hK_conv h0 hcharts p₀
  obtain ⟨hh, hh0, hdf, U, V, hUo, hU0, _, _, hSV⟩ := hcp
  have hΦe2 : Φ (e3 2) = ‖ξ₀‖⁻¹ • ξ₀ := hNp₀
  let G : E2 → E2 := fun x => proj2 (Φ.symm (chartUnitNormal Φ h x))
  have hG0 : G 0 = 0 := by
    simp [G, chartUnitNormal_zero Φ hdf]
  have hG_cd : ContDiff ℝ 1 G :=
    proj2.contDiff.comp (Φ.symm.toContinuousLinearMap.contDiff.comp (contDiff_chartUnitNormal Φ hh))
  let L : E2 →L[ℝ] E2 := fderiv ℝ G 0
  have hL_inner : ∀ v u : E2,
      inner ℝ (L v) u = secondFF hK_comp hK_conv h0 hcharts p₀ (Φ (embed2 v)) (Φ (embed2 u)) := by
    intro v u
    have hfd_G : HasFDerivAt G
        ((proj2.comp Φ.symm.toContinuousLinearMap).comp (fderiv ℝ (chartUnitNormal Φ h) 0)) 0 :=
      (proj2.comp Φ.symm.toContinuousLinearMap).hasFDerivAt.comp 0
        ((contDiff_chartUnitNormal Φ hh).differentiable (by decide) 0).hasFDerivAt
    have hLv : L v = proj2 (Φ.symm (fderiv ℝ (chartUnitNormal Φ h) 0 v)) := by
      simp [L, hfd_G.fderiv]
    rw [hLv, ← inner_embed2, ← Φ.inner_map_map]
    have hproj_eq : Φ (embed2 (proj2 (Φ.symm (fderiv ℝ (chartUnitNormal Φ h) 0 v)))) =
        projTangent hK_comp hK_conv h0 hcharts p₀ (fderiv ℝ (chartUnitNormal Φ h) 0 v) :=
      phi_embed2_proj2_eq_projTangent hK_comp hK_conv h0 hcharts p₀ rfl _
    rw [hproj_eq]
    have hsub : inner ℝ (projTangent hK_comp hK_conv h0 hcharts p₀ (fderiv ℝ (chartUnitNormal Φ h) 0 v))
        (Φ (embed2 u)) = inner ℝ (fderiv ℝ (chartUnitNormal Φ h) 0 v) (Φ (embed2 u)) := by
      unfold projTangent
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      have horth : inner ℝ (outwardNormal hK_comp hK_conv h0 hcharts p₀) (Φ (embed2 u)) = 0 := by
        change inner ℝ (Φ (e3 2)) (Φ (embed2 u)) = 0
        rw [Φ.inner_map_map, real_inner_comm, inner_embed2_e3_two]
      rw [horth, mul_zero, sub_zero]
    rw [hsub, weingarten_chartUnitNormal_zero Φ hh hdf v u]
    unfold secondFF
    simp [Φ, h]
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hΦv_ne : Φ (embed2 v) ≠ 0 := by
      intro hz
      have hnorm := congrArg norm hz
      rw [Φ.norm_map, norm_embed2, norm_zero] at hnorm
      exact hv0 (norm_eq_zero.mp hnorm)
    have hΦv_orth : inner ℝ (Φ (embed2 v)) (outwardNormal hK_comp hK_conv h0 hcharts p₀) = 0 := by
      change inner ℝ (Φ (embed2 v)) (Φ (e3 2)) = 0
      rw [Φ.inner_map_map, inner_embed2_e3_two]
    have hpos_v : 0 < secondFF hK_comp hK_conv h0 hcharts p₀ (Φ (embed2 v)) (Φ (embed2 v)) :=
      secondFF_pos_of_gaussCurv_pos hK_comp hK_conv h0 hcharts (hKpos p₀) hΦv_ne hΦv_orth
    rw [← hL_inner v v, hv, inner_zero_left] at hpos_v
    exact lt_irrefl 0 hpos_v
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  let L_equiv : E2 ≃L[ℝ] E2 :=
    ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hL_inj)
      (LinearMap.range_eq_top.mpr hL_surj)
  have hG_strict : HasStrictFDerivAt G (L_equiv : E2 →L[ℝ] E2) 0 := by
    have h := (hG_cd.contDiffAt (x := 0)).hasStrictFDerivAt (by decide)
    exact h
  let G_inv : E2 → E2 := hG_strict.localInverse G L_equiv 0
  have hG_inv_0 : G_inv 0 = 0 := by
    have h := hG_strict.localInverse_apply_image
    rwa [hG0] at h
  have hG_inv_cd : ContDiffAt ℝ 1 G_inv 0 := by
    have h := (hG_cd.contDiffAt (x := 0)).to_localInverse (f' := L_equiv)
      (hG_strict.hasFDerivAt) (by decide)
    rw [hG0] at h
    exact h
  have hG_inv_fderiv : HasFDerivAt G_inv (L_equiv.symm : E2 →L[ℝ] E2) 0 := by
    have h := hG_strict.to_localInverse.hasFDerivAt
    simpa [hG0] using h
  have hG_right : ∀ᶠ y : E2 in nhds 0, G (G_inv y) = y := by
    have h := hG_strict.eventually_right_inverse
    simpa [hG0] using h
  let unitVec : E3 → E3 := fun ξ => ‖ξ‖⁻¹ • ξ
  let yMap : E3 → E2 := fun ξ => proj2 (Φ.symm (unitVec ξ))
  have hyMap0 : yMap ξ₀ = 0 := by
    simp only [yMap, unitVec, ← hΦe2, Φ.symm_apply_apply, proj2_e3_two]
  have hunit_cd : ContDiffAt ℝ 1 unitVec ξ₀ :=
    ((contDiffAt_id.norm ℝ hξ₀).inv (norm_ne_zero_iff.mpr hξ₀)).smul contDiffAt_id
  have hyMap_cd : ContDiffAt ℝ 1 yMap ξ₀ :=
    (proj2.contDiff.comp Φ.symm.toContinuousLinearMap.contDiff).contDiffAt.comp ξ₀ hunit_cd
  let locInv : E3 → E3 := fun ξ => chartPoint p₀.1 Φ h (G_inv (yMap ξ))
  have hlocInv_cd : ContDiffAt ℝ 1 locInv ξ₀ := by
    have hcp_cd : ContDiff ℝ 2 (chartPoint p₀.1 Φ h) := by
      have heq : chartPoint p₀.1 Φ h = fun x => p₀.1 + Φ (embed2 x + h x • e3 2) := by
        funext x; exact chartPoint_eq_embed2 p₀.1 Φ h x
      rw [heq]
      exact contDiff_const.add
        (Φ.toContinuousLinearMap.contDiff.comp (embed2.contDiff.add (hh.smul contDiff_const)))
    have hgy_cd : ContDiffAt ℝ 1 (fun ξ => G_inv (yMap ξ)) ξ₀ := by
      rw [← hyMap0] at hG_inv_cd
      exact hG_inv_cd.comp ξ₀ hyMap_cd
    exact (hcp_cd.of_le (by decide)).contDiffAt.comp ξ₀ hgy_cd
  have hmatch : invGauss hK_comp hK_conv h0 hcharts hKpos =ᶠ[nhds ξ₀] locInv := by
    have hgy_cont : ContinuousAt (fun ξ => G_inv (yMap ξ)) ξ₀ :=
      (by rw [← hyMap0] at hG_inv_cd; exact hG_inv_cd.continuousAt.comp hyMap_cd.continuousAt)
    have hgy0 : G_inv (yMap ξ₀) = 0 := by rw [hyMap0, hG_inv_0]
    have h1 : ∀ᶠ ξ in nhds ξ₀, ξ ≠ 0 := isOpen_compl_singleton.mem_nhds hξ₀
    have h2 : ∀ᶠ ξ in nhds ξ₀, G_inv (yMap ξ) ∈ U :=
      hgy_cont.preimage_mem_nhds (by simpa [hgy0] using hUo.mem_nhds hU0)
    have h3 : ∀ᶠ ξ in nhds ξ₀, G (G_inv (yMap ξ)) = yMap ξ := by
      have ht : Filter.Tendsto yMap (nhds ξ₀) (nhds 0) := by
        have := hyMap_cd.continuousAt.tendsto
        rwa [hyMap0] at this
      exact ht.eventually hG_right
    have h4 : ∀ᶠ ξ in nhds ξ₀,
        0 < inner ℝ (chartPoint p₀.1 Φ h (G_inv (yMap ξ)))
          (chartUnitNormal Φ h (G_inv (yMap ξ))) := by
      have hcont_inn : ContinuousAt (fun ξ =>
          inner ℝ (chartPoint p₀.1 Φ h (G_inv (yMap ξ)))
            (chartUnitNormal Φ h (G_inv (yMap ξ)))) ξ₀ :=
        ((continuous_chartPoint hh.continuous).continuousAt.comp hgy_cont).inner
          ((continuous_chartUnitNormal Φ hh).continuousAt.comp hgy_cont)
      have hval0 : 0 < inner ℝ (chartPoint p₀.1 Φ h (G_inv (yMap ξ₀)))
          (chartUnitNormal Φ h (G_inv (yMap ξ₀))) := by
        rw [hgy0, chartPoint_zero p₀.1 Φ h hh0, chartUnitNormal_zero Φ hdf]
        exact hpos₀
      exact hcont_inn.preimage_mem_nhds (Ioi_mem_nhds hval0)
    have h5 : ∀ᶠ ξ in nhds ξ₀, 0 < (Φ.symm (chartUnitNormal Φ h (G_inv (yMap ξ)))) 2 := by
      have hcont2 : ContinuousAt (fun ξ =>
          (Φ.symm (chartUnitNormal Φ h (G_inv (yMap ξ)))) 2) ξ₀ :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp Φ.symm.continuous).continuousAt.comp
          ((continuous_chartUnitNormal Φ hh).continuousAt.comp hgy_cont)
      have hval0 : 0 < (Φ.symm (chartUnitNormal Φ h (G_inv (yMap ξ₀)))) 2 := by
        rw [hgy0, chartUnitNormal_zero Φ hdf, Φ.symm_apply_apply]
        simp [e3_apply]
      exact hcont2.preimage_mem_nhds (Ioi_mem_nhds hval0)
    have h6 : ∀ᶠ ξ in nhds ξ₀, 0 < (Φ.symm (unitVec ξ)) 2 := by
      have hcont2 : ContinuousAt (fun ξ => (Φ.symm (unitVec ξ)) 2) ξ₀ :=
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp Φ.symm.continuous).continuousAt.comp
          hunit_cd.continuousAt
      have hval0 : 0 < (Φ.symm (unitVec ξ₀)) 2 := by
        simp only [unitVec, ← hΦe2, Φ.symm_apply_apply, e3_apply, ↓reduceIte]
        norm_num
      exact hcont2.preimage_mem_nhds (Ioi_mem_nhds hval0)
    filter_upwards [h1, h2, h3, h4, h5, h6] with ξ hξ hUξ hGξ hposξ hc5 hc6
    let x := G_inv (yMap ξ)
    let q : frontier K := ⟨chartPoint p₀.1 Φ h x, by
      have hm : chartPoint p₀.1 Φ h x ∈ chartPoint p₀.1 Φ h '' U := Set.mem_image_of_mem _ hUξ
      rw [← hSV] at hm; exact hm.1⟩
    have hNq : outwardNormal hK_comp hK_conv h0 hcharts q = chartUnitNormal Φ h x :=
      outwardNormal_chartPoint hK_comp hK_conv h0 hcharts hh hUo hSV hUξ hposξ
    have hnorm_u : ‖Φ.symm (chartUnitNormal Φ h x)‖ = 1 := by
      rw [Φ.symm.norm_map, norm_chartUnitNormal]
    have hnorm_v : ‖Φ.symm (unitVec ξ)‖ = 1 := by
      rw [Φ.symm.norm_map, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hEq_symm : Φ.symm (chartUnitNormal Φ h x) = Φ.symm (unitVec ξ) :=
      eq_of_norm_one_proj2_eq_coord2_pos hnorm_u hnorm_v hGξ hc5 hc6
    have hEq_N : outwardNormal hK_comp hK_conv h0 hcharts q = unitVec ξ := by
      rw [hNq]
      exact Φ.symm.injective hEq_symm
    let r : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos ξ,
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hξ⟩
    have hNr : outwardNormal hK_comp hK_conv h0 hcharts r = unitVec ξ :=
      outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hξ
    have hrq : r = q :=
      outwardNormal_eq_imp_eq_of_gaussCurv_pos hK_comp hK_conv h0 hcharts (hKpos q)
        (hNr.trans hEq_N.symm)
    exact congrArg Subtype.val hrq
  have hinv_cd : ContDiffAt ℝ 1 (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ :=
    hlocInv_cd.congr_of_eventuallyEq hmatch
  have hfd_eq : fderiv ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ =
      fderiv ℝ locInv ξ₀ := hmatch.fderiv_eq
  have hlocInv_fd : HasFDerivAt locInv
      ((Φ.toContinuousLinearMap.comp embed2).comp
        ((L_equiv.symm : E2 →L[ℝ] E2).comp (fderiv ℝ yMap ξ₀))) ξ₀ := by
    have hcp_fd : HasFDerivAt (chartPoint p₀.1 Φ h) (Φ.toContinuousLinearMap.comp embed2)
        (G_inv (yMap ξ₀)) := by
      rw [hyMap0, hG_inv_0]
      have h1 := hasFDerivAt_chartPoint (p := p₀.1) (Φ := Φ) (hh.differentiable (by decide) 0)
      rwa [hdf, ContinuousLinearMap.zero_smulRight, add_zero] at h1
    have hgy_fd : HasFDerivAt (fun ξ => G_inv (yMap ξ))
        ((L_equiv.symm : E2 →L[ℝ] E2).comp (fderiv ℝ yMap ξ₀)) ξ₀ := by
      have h1 : HasFDerivAt G_inv (L_equiv.symm : E2 →L[ℝ] E2) (yMap ξ₀) := by
        rw [hyMap0]; exact hG_inv_fderiv
      exact h1.comp ξ₀ (hyMap_cd.differentiableAt (by decide)).hasFDerivAt
    exact hcp_fd.comp ξ₀ hgy_fd
  refine ⟨hinv_cd, ?_, ?_⟩
  · intro w
    rw [hfd_eq, hlocInv_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    have hξ₀_eq : ξ₀ = ‖ξ₀‖ • Φ (e3 2) := by
      rw [hΦe2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ₀), one_smul]
    change inner ℝ (Φ (embed2 (L_equiv.symm (fderiv ℝ yMap ξ₀ w)))) ξ₀ = 0
    rw [hξ₀_eq, inner_smul_right, Φ.inner_map_map, inner_embed2_e3_two, mul_zero]
  · intro hξ₀_norm w v hw hv
    have hΦe2' : Φ (e3 2) = ξ₀ := by simpa [hξ₀_norm] using hΦe2
    have hyMap_eq : yMap = fun ξ => ‖ξ‖⁻¹ • proj2 (Φ.symm ξ) := by
      funext ξ; simp [yMap, unitVec, map_smul]
    have hinv_diff : DifferentiableAt ℝ (fun ξ : E3 => ‖ξ‖⁻¹) ξ₀ :=
      (((contDiffAt_id (n := 1)).norm ℝ hξ₀).inv (norm_ne_zero_iff.mpr hξ₀)).differentiableAt (by decide)
    have hproj_fd : HasFDerivAt (fun ξ : E3 => proj2 (Φ.symm ξ))
        (proj2.comp Φ.symm.toContinuousLinearMap) ξ₀ :=
      (proj2.comp Φ.symm.toContinuousLinearMap).hasFDerivAt
    have hyMap_fd : HasFDerivAt yMap (proj2.comp Φ.symm.toContinuousLinearMap) ξ₀ := by
      have hsm := hinv_diff.hasFDerivAt.smul hproj_fd
      have hp0 : proj2 (Φ.symm ξ₀) = 0 := by rw [← hΦe2', Φ.symm_apply_apply, proj2_e3_two]
      rw [hξ₀_norm, inv_one, one_smul, hp0, ContinuousLinearMap.smulRight_zero, add_zero] at hsm
      rw [hyMap_eq]
      exact hsm
    have hyw : fderiv ℝ yMap ξ₀ w = proj2 (Φ.symm w) := by
      rw [hyMap_fd.fderiv]
      rfl
    have hfd_w : fderiv ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos) ξ₀ w =
        Φ (embed2 (L_equiv.symm (proj2 (Φ.symm w)))) := by
      rw [hfd_eq, hlocInv_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, hyw]
      rfl
    have hv_coord2 : (Φ.symm v) 2 = 0 := by
      have h1 : inner ℝ (Φ.symm v) (e3 2) = 0 := by
        rw [← Φ.inner_map_map, Φ.apply_symm_apply, hΦe2']
        exact hv
      rwa [inner_e3] at h1
    have hw_coord2 : (Φ.symm w) 2 = 0 := by
      have h1 : inner ℝ (Φ.symm w) (e3 2) = 0 := by
        rw [← Φ.inner_map_map, Φ.apply_symm_apply, hΦe2']
        exact hw
      rwa [inner_e3] at h1
    have hv_eq : v = Φ (embed2 (proj2 (Φ.symm v))) := by
      have h1 := eq_embed2_add_e3_two (Φ.symm v)
      rw [hv_coord2, zero_smul, add_zero] at h1
      have h2 := congrArg Φ h1
      rwa [Φ.apply_symm_apply] at h2
    have hw_eq : w = Φ (embed2 (proj2 (Φ.symm w))) := by
      have h1 := eq_embed2_add_e3_two (Φ.symm w)
      rw [hw_coord2, zero_smul, add_zero] at h1
      have h2 := congrArg Φ h1
      rwa [Φ.apply_symm_apply] at h2
    rw [hfd_w]
    nth_rw 1 [hv_eq]
    rw [← hL_inner (L_equiv.symm (proj2 (Φ.symm w))) (proj2 (Φ.symm v))]
    change inner ℝ (L_equiv (L_equiv.symm (proj2 (Φ.symm w)))) (proj2 (Φ.symm v)) = inner ℝ w v
    rw [L_equiv.apply_symm_apply, ← inner_embed2, ← Φ.inner_map_map, ← hw_eq, ← hv_eq]

/-- For a strictly convex (`K > 0`) compact `C²` body, the support function `supportFn K`
is `C²` at every nonzero vector `ξ₀ ≠ 0`. -/
theorem contDiffAt_supportFn {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {ξ₀ : E3} (hξ₀ : ξ₀ ≠ 0) :
    ContDiffAt ℝ 2 (supportFn K) ξ₀ := by
  have h1 : (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 := by norm_num
  rw [h1, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun ξ => innerSL ℝ (invGauss hK_comp hK_conv h0 hcharts hKpos ξ), ?_, ?_⟩
  · refine ⟨{(0 : E3)}ᶜ, isOpen_compl_singleton.mem_nhds hξ₀, fun ξ hξ => ?_⟩
    exact hasFDerivAt_supportFn hK_comp hK_conv h0 hcharts hKpos hξ
  · have hinv := (contDiffAt_invGauss_and_weingarten hK_comp hK_conv h0 hcharts hKpos hξ₀).1
    exact (innerSL ℝ (E := E3)).contDiff.contDiffAt.comp ξ₀ hinv

/-- Coordinate projections on `E2`. -/
noncomputable abbrev projE2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Polynomial stereographic lift `x ↦ (2 x₀, 2 x₁, 1 - x₀² - x₁²) = (1 + ‖x‖²) • stereoNorth x`. -/
noncomputable def stereoLift (x : E2) : E3 :=
  vec3 (2 * x 0) (2 * x 1) (1 - x 0 ^ 2 - x 1 ^ 2)

lemma stereoLift_eq_smul_stereoNorth (x : E2) :
    stereoLift x = (1 + x 0 ^ 2 + x 1 ^ 2) • stereoNorth (x 0, x 1) := by
  have hd : 1 + x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (stereo_denom_pos (x 0, x 1)).ne'
  ext i
  fin_cases i <;> simp [stereoLift, stereoNorth, vec3, e3_apply] <;> field_simp [hd]

lemma norm_stereoLift (x : E2) : ‖stereoLift x‖ = 1 + x 0 ^ 2 + x 1 ^ 2 := by
  rw [stereoLift_eq_smul_stereoNorth, norm_smul, norm_stereoNorth, mul_one,
    Real.norm_of_nonneg (stereo_denom_pos (x 0, x 1)).le]

lemma stereoLift_ne_zero (x : E2) : stereoLift x ≠ 0 := by
  intro hz
  have h := norm_stereoLift x
  rw [hz, norm_zero] at h
  linarith [stereo_denom_pos (x 0, x 1)]

lemma contDiff_stereoLift : ContDiff ℝ 2 stereoLift := by
  have hc0 : ContDiff ℝ 2 (fun x : E2 => x 0) := (projE2 0).contDiff
  have hc1 : ContDiff ℝ 2 (fun x : E2 => x 1) := (projE2 1).contDiff
  have heq : stereoLift = fun x : E2 =>
      (2 * x 0) • e3 0 + (2 * x 1) • e3 1 + (1 - x 0 ^ 2 - x 1 ^ 2) • e3 2 := by
    funext x; rfl
  rw [heq]
  exact (((contDiff_const.mul hc0).smul contDiff_const).add
    ((contDiff_const.mul hc1).smul contDiff_const)).add
    (((contDiff_const.sub (hc0.pow 2)).sub (hc1.pow 2)).smul contDiff_const)

lemma hasFDerivAt_stereoLift (x : E2) :
    HasFDerivAt stereoLift
      (((2 : ℝ) • projE2 0).smulRight (e3 0) +
       ((2 : ℝ) • projE2 1).smulRight (e3 1) +
       ((-2 * x 0) • projE2 0 + (-2 * x 1) • projE2 1).smulRight (e3 2)) x := by
  have hp0 : HasFDerivAt (fun y : E2 => y 0) (projE2 0) x := (projE2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : E2 => y 1) (projE2 1) x := (projE2 1).hasFDerivAt
  have h0 : HasFDerivAt (fun y : E2 => (2 * y 0) • e3 0)
      (((2 : ℝ) • projE2 0).smulRight (e3 0)) x :=
    (hp0.const_mul 2).smul_const (e3 0)
  have h1 : HasFDerivAt (fun y : E2 => (2 * y 1) • e3 1)
      (((2 : ℝ) • projE2 1).smulRight (e3 1)) x :=
    (hp1.const_mul 2).smul_const (e3 1)
  have h2_scalar : HasFDerivAt (fun y : E2 => 1 - y 0 ^ 2 - y 1 ^ 2)
      ((-2 * x 0) • projE2 0 + (-2 * x 1) • projE2 1) x := by
    have hsq0 : HasFDerivAt (fun y : E2 => y 0 ^ 2) ((2 * x 0) • projE2 0) x := by
      have h := hp0.pow 2
      simpa [mul_comm, mul_assoc] using h
    have hsq1 : HasFDerivAt (fun y : E2 => y 1 ^ 2) ((2 * x 1) • projE2 1) x := by
      have h := hp1.pow 2
      simpa [mul_comm, mul_assoc] using h
    have hs := ((hasFDerivAt_const (1 : ℝ) x).fun_sub hsq0).fun_sub hsq1
    refine hs.congr_fderiv ?_
    ext v
    simp [projE2]
    ring
  have h2 := h2_scalar.smul_const (e3 2)
  have heq : stereoLift = fun y : E2 =>
      (2 * y 0) • e3 0 + (2 * y 1) • e3 1 + (1 - y 0 ^ 2 - y 1 ^ 2) • e3 2 := by
    funext y; rfl
  rw [heq]
  exact (h0.add h1).add h2

lemma fderiv_stereoLift_e2_zero (x : E2) :
    fderiv ℝ stereoLift x (e2 0) =
      (2 * x 0) • stereoNorth (x 0, x 1) + (2 : ℝ) • stereoNorthE1 (x 0, x 1) := by
  rw [(hasFDerivAt_stereoLift x).fderiv]
  have hd : 1 + x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (stereo_denom_pos (x 0, x 1)).ne'
  ext i
  fin_cases i <;>
    simp [projE2, stereoNorth, stereoNorthE1, vec3, e3_apply, e2_apply] <;>
    field_simp [hd] <;> ring

lemma fderiv_stereoLift_e2_one (x : E2) :
    fderiv ℝ stereoLift x (e2 1) =
      (2 * x 1) • stereoNorth (x 0, x 1) + (2 : ℝ) • stereoNorthE2 (x 0, x 1) := by
  rw [(hasFDerivAt_stereoLift x).fderiv]
  have hd : 1 + x 0 ^ 2 + x 1 ^ 2 ≠ 0 := (stereo_denom_pos (x 0, x 1)).ne'
  ext i
  fin_cases i <;>
    simp [projE2, stereoNorth, stereoNorthE2, vec3, e3_apply, e2_apply] <;>
    field_simp [hd] <;> ring

lemma hasFDerivAt_stereoNorth_E2 (x : E2) :
    HasFDerivAt (fun y : E2 => stereoNorth (y 0, y 1))
      ((projE2 0).smulRight ((2 / (1 + x 0 ^ 2 + x 1 ^ 2)) • stereoNorthE1 (x 0, x 1)) +
       (projE2 1).smulRight ((2 / (1 + x 0 ^ 2 + x 1 ^ 2)) • stereoNorthE2 (x 0, x 1))) x := by
  let d : E2 → ℝ := fun y => 1 + y 0 ^ 2 + y 1 ^ 2
  have hd_pos : 0 < d x := stereo_denom_pos (x 0, x 1)
  have hd_ne : d x ≠ 0 := hd_pos.ne'
  have hp0 : HasFDerivAt (fun y : E2 => y 0) (projE2 0) x := (projE2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : E2 => y 1) (projE2 1) x := (projE2 1).hasFDerivAt
  have hd_fd : HasFDerivAt d
      ((2 * x 0) • projE2 0 + (2 * x 1) • projE2 1) x := by
    have hsq0 : HasFDerivAt (fun y : E2 => y 0 ^ 2) ((2 * x 0) • projE2 0) x := by
      simpa [mul_comm, mul_assoc] using hp0.pow 2
    have hsq1 : HasFDerivAt (fun y : E2 => y 1 ^ 2) ((2 * x 1) • projE2 1) x := by
      simpa [mul_comm, mul_assoc] using hp1.pow 2
    have hs := ((hasFDerivAt_const (1 : ℝ) x).fun_add hsq0).fun_add hsq1
    refine hs.congr_fderiv ?_
    ext v
    simp [projE2]
  have hd_inv_fd : HasFDerivAt (fun y : E2 => (d y)⁻¹)
      ((-(d x ^ 2)⁻¹) • ((2 * x 0) • projE2 0 + (2 * x 1) • projE2 1)) x := by
    have h := (hasDerivAt_inv hd_ne).comp_hasFDerivAt x hd_fd
    refine h.congr_fderiv ?_
    ext v
    simp [projE2]
  have hsm := hd_inv_fd.fun_smul (hasFDerivAt_stereoLift x)
  have heq : (fun y : E2 => stereoNorth (y 0, y 1)) = fun y : E2 => (d y)⁻¹ • stereoLift y := by
    funext y
    rw [stereoLift_eq_smul_stereoNorth y, smul_smul, inv_mul_cancel₀ (stereo_denom_pos (y 0, y 1)).ne',
      one_smul]
  rw [heq]
  refine hsm.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [d, projE2, stereoLift, stereoNorthE1, stereoNorthE2, vec3, e3_apply] <;>
    field_simp [hd_ne] <;> ring

lemma fderiv_stereoLift_const_apply (v : E2) :
    (fun x : E2 => fderiv ℝ stereoLift x v) =
      fun x : E2 => (2 * v 0) • e3 0 + (2 * v 1) • e3 1 +
        ((-2 * x 0 * v 0) + (-2 * x 1 * v 1)) • e3 2 := by
  funext x
  rw [(hasFDerivAt_stereoLift x).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, projE2, smul_eq_mul]
  congr 1

lemma hasFDerivAt_fderiv_stereoLift (x v : E2) :
    HasFDerivAt (fun y : E2 => fderiv ℝ stereoLift y v)
      (((-2 * v 0) • projE2 0 + (-2 * v 1) • projE2 1).smulRight (e3 2)) x := by
  rw [fderiv_stereoLift_const_apply v]
  have hp0 : HasFDerivAt (fun y : E2 => y 0) (projE2 0) x := (projE2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : E2 => y 1) (projE2 1) x := (projE2 1).hasFDerivAt
  have hs0 : HasFDerivAt (fun y : E2 => (-2 * y 0 * v 0)) ((-2 * v 0) • projE2 0) x := by
    have h := hp0.const_mul (-2 * v 0)
    have hfun : (fun y : E2 => (-2 * v 0) * y 0) = fun y : E2 => -2 * y 0 * v 0 := by
      funext y; ring
    rwa [hfun] at h
  have hs1 : HasFDerivAt (fun y : E2 => (-2 * y 1 * v 1)) ((-2 * v 1) • projE2 1) x := by
    have h := hp1.const_mul (-2 * v 1)
    have hfun : (fun y : E2 => (-2 * v 1) * y 1) = fun y : E2 => -2 * y 1 * v 1 := by
      funext y; ring
    rwa [hfun] at h
  have h2 := (hs0.add hs1).smul_const (e3 2)
  have htot := (hasFDerivAt_const ((2 * v 0) • e3 0 + (2 * v 1) • e3 1) x).fun_add h2
  refine htot.congr_fderiv ?_
  ext u
  simp

/-- Decomposition of any vector orthogonal to `stereoNorth xy` in the orthonormal basis
`(stereoNorthE1 xy, stereoNorthE2 xy)`. -/
lemma stereoNorth_orthonormal_decomp (xy : ℝ × ℝ) {w : E3}
    (hw : inner ℝ w (stereoNorth xy) = 0) :
    w = inner ℝ w (stereoNorthE1 xy) • stereoNorthE1 xy +
        inner ℝ w (stereoNorthE2 xy) • stereoNorthE2 xy := by
  set d : ℝ := 1 + xy.1 ^ 2 + xy.2 ^ 2
  have hd_pos : 0 < d := stereo_denom_pos xy
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have horth : ∀ z : E3,
      inner ℝ z (stereoNorthE1 xy) = 0 →
      inner ℝ z (stereoNorthE2 xy) = 0 →
      inner ℝ z (stereoNorth xy) = 0 → z = 0 := by
    intro z hz1 hz2 hzu
    have hz_eq : z = vec3 (z 0) (z 1) (z 2) := by
      ext i; fin_cases i <;> simp [vec3, e3_apply]
    rw [hz_eq, stereoNorthE1, inner_vec3] at hz1
    rw [hz_eq, stereoNorthE2, inner_vec3] at hz2
    rw [hz_eq, stereoNorth, inner_vec3] at hzu
    have h1' : z 0 * (1 - xy.1 ^ 2 + xy.2 ^ 2) + z 1 * (-2 * xy.1 * xy.2) + z 2 * (-2 * xy.1) = 0 := by
      have := congrArg (· * d) hz1; dsimp only [d] at this; field_simp [hd_ne] at this; linarith
    have h2' : z 0 * (-2 * xy.1 * xy.2) + z 1 * (1 + xy.1 ^ 2 - xy.2 ^ 2) + z 2 * (-2 * xy.2) = 0 := by
      have := congrArg (· * d) hz2; dsimp only [d] at this; field_simp [hd_ne] at this; linarith
    have h3' : z 0 * (2 * xy.1) + z 1 * (2 * xy.2) + z 2 * (1 - xy.1 ^ 2 - xy.2 ^ 2) = 0 := by
      have := congrArg (· * d) hzu; dsimp only [d] at this; field_simp [hd_ne] at this; linarith
    have hsum : d ^ 2 * ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) =
        (z 0 * (1 - xy.1 ^ 2 + xy.2 ^ 2) + z 1 * (-2 * xy.1 * xy.2) + z 2 * (-2 * xy.1)) ^ 2 +
        (z 0 * (-2 * xy.1 * xy.2) + z 1 * (1 + xy.1 ^ 2 - xy.2 ^ 2) + z 2 * (-2 * xy.2)) ^ 2 +
        (z 0 * (2 * xy.1) + z 1 * (2 * xy.2) + z 2 * (1 - xy.1 ^ 2 - xy.2 ^ 2)) ^ 2 := by
      dsimp only [d]; ring
    rw [h1', h2', h3'] at hsum
    have hsq0 : (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 = 0 := by
      have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
      nlinarith
    have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (by linarith [hsq0, sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
    have hz1 : z 1 = 0 := sq_eq_zero_iff.mp (by linarith [hsq0, sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
    have hz2 : z 2 = 0 := sq_eq_zero_iff.mp (by linarith [hsq0, sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)])
    ext i
    fin_cases i
    · simpa using hz0
    · simpa using hz1
    · simpa using hz2
  have hdiff := horth (w - (inner ℝ w (stereoNorthE1 xy) • stereoNorthE1 xy +
      inner ℝ w (stereoNorthE2 xy) • stereoNorthE2 xy))
    (by rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_stereoNorthE1,
          real_inner_comm (stereoNorthE1 xy) (stereoNorthE2 xy), inner_stereoNorthE1_E2]; ring)
    (by rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_stereoNorthE2, inner_stereoNorthE1_E2]; ring)
    (by rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hw,
          inner_stereoNorthE1_pos, inner_stereoNorthE2_pos]; ring)
  exact sub_eq_zero.mp hdiff

/-- Stereographic support potential `w(x) = supportFn K (Ψ (2 x₀, 2 x₁, 1 - x₀² - x₁²))`. -/
noncomputable def stereoSupport (K : Set E3) (Ψ : E3 ≃ₗᵢ[ℝ] E3) (x : E2) : ℝ :=
  supportFn K (Ψ (stereoLift x))

/-- For a strictly convex (`K > 0`) compact `C²` body, `stereoSupport K Ψ` is globally `C²` on `E2`. -/
theorem contDiff_stereoSupport {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) :
    ContDiff ℝ 2 (stereoSupport K Ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hne : Ψ (stereoLift x) ≠ 0 := by
    intro hz
    exact stereoLift_ne_zero x (Ψ.injective (by simpa using hz))
  have hs := contDiffAt_supportFn hK_comp hK_conv h0 hcharts hKpos hne
  have hl : ContDiffAt ℝ 2 (fun y : E2 => Ψ (stereoLift y)) x :=
    (Ψ.toContinuousLinearMap.contDiff.comp contDiff_stereoLift).contDiffAt
  exact hs.comp x hl

/-- 2×2 symmetric matrix inversion identity for the traceless Hopf differential. -/
lemma inverse_symm2x2_complex_hopf {b11 b12 b22 a11 a12 a21 a22 : ℝ}
    (hK : 0 < b11 * b22 - b12 ^ 2)
    (h11 : a11 * b11 + a12 * b12 = 1)
    (h12 : a11 * b12 + a12 * b22 = 0)
    (h21 : a21 * b11 + a22 * b12 = 0)
    (h22 : a21 * b12 + a22 * b22 = 1) :
    a11 - a22 = -(b11 - b22) / (b11 * b22 - b12 ^ 2) ∧
    a12 = -b12 / (b11 * b22 - b12 ^ 2) := by
  have hKne : b11 * b22 - b12 ^ 2 ≠ 0 := hK.ne'
  have ha11 : a11 = b22 / (b11 * b22 - b12 ^ 2) := by
    rw [eq_div_iff hKne]
    linear_combination b22 * h11 - b12 * h12
  have ha12 : a12 = -b12 / (b11 * b22 - b12 ^ 2) := by
    rw [eq_div_iff hKne]
    linear_combination -b12 * h11 + b11 * h12
  have ha22 : a22 = b11 / (b11 * b22 - b12 ^ 2) := by
    rw [eq_div_iff hKne]
    linear_combination -b12 * h21 + b11 * h22
  exact ⟨by rw [ha11, ha22]; field_simp [hKne]; ring, ha12⟩

/-- Exact master identity: for a strictly convex (`K > 0`) compact `C²` body, the complex Hessian
of the stereographic support potential equals a strictly negative real multiple of `hopfComplex`
at every point `x : E2` with zero error term. -/
theorem complexHessian_stereoSupport_eq {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (x : E2) :
    let u : E3 := Ψ (stereoNorth (x 0, x 1))
    let hu : u ≠ 0 := by
      intro hz; have h1 : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
    complexHessian (stereoSupport K Ψ) x =
      -((8 / ((1 + x 0 ^ 2 + x 1 ^ 2) * gaussCurv hK_comp hK_conv h0 hcharts p) : ℝ) : ℂ) *
        hopfComplex hK_comp hK_conv h0 hcharts p
          (Ψ (stereoNorthE1 (x 0, x 1)))
          (Ψ (stereoNorthE2 (x 0, x 1))) := by
  intro u hu p
  set invG := invGauss hK_comp hK_conv h0 hcharts hKpos
  set b₁ : E3 := Ψ (stereoNorthE1 (x 0, x 1))
  set b₂ : E3 := Ψ (stereoNorthE2 (x 0, x 1))
  set d : ℝ := 1 + x 0 ^ 2 + x 1 ^ 2
  have hd_pos : 0 < d := stereo_denom_pos (x 0, x 1)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = u := by
    have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu
    simpa [p, hu_norm] using h
  have hb₁ : ‖b₁‖ = 1 := by simp [b₁, norm_stereoNorthE1]
  have hb₂ : ‖b₂‖ = 1 := by simp [b₂, norm_stereoNorthE2]
  have hb₁₂ : inner ℝ b₁ b₂ = 0 := by simp [b₁, b₂, inner_stereoNorthE1_E2]
  have hb₁u : inner ℝ b₁ u = 0 := by simp [b₁, u, inner_stereoNorthE1_pos]
  have hb₂u : inner ℝ b₂ u = 0 := by simp [b₂, u, inner_stereoNorthE2_pos]
  have hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by rwa [hNp]
  have hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by rwa [hNp]
  have hcomp_invG : (fun y : E2 => invG (Ψ (stereoLift y))) =
      fun y : E2 => invG (Ψ (stereoNorth (y 0, y 1))) := by
    funext y
    rw [stereoLift_eq_smul_stereoNorth y, map_smul]
    have hne_sn : Ψ (stereoNorth (y 0, y 1)) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoNorth (y 0, y 1))‖ = 1 := by simp [norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    exact invGauss_smul_pos hK_comp hK_conv h0 hcharts hKpos (stereo_denom_pos (y 0, y 1)) hne_sn
  have hfderiv_w : ∀ (y v : E2), fderiv ℝ (stereoSupport K Ψ) y v =
      inner ℝ (invG (Ψ (stereoNorth (y 0, y 1)))) (Ψ (fderiv ℝ stereoLift y v)) := by
    intro y v
    have hne : Ψ (stereoLift y) ≠ 0 := by
      intro hz; exact stereoLift_ne_zero y (Ψ.injective (by simpa using hz))
    have hs := hasFDerivAt_supportFn hK_comp hK_conv h0 hcharts hKpos hne
    have hl : HasFDerivAt (fun z : E2 => Ψ (stereoLift z))
        (Ψ.toContinuousLinearMap.comp (fderiv ℝ stereoLift y)) y := by
      have h1 := (hasFDerivAt_stereoLift y)
      rw [← h1.fderiv] at h1
      exact Ψ.toContinuousLinearMap.hasFDerivAt.comp y h1
    have hcomp := hs.comp y hl
    have hval := congrArg (fun L : E2 →L[ℝ] ℝ => L v) hcomp.fderiv
    have heq_y : invG (Ψ (stereoLift y)) = invG (Ψ (stereoNorth (y 0, y 1))) :=
      congrFun hcomp_invG y
    change (fderiv ℝ (supportFn K ∘ fun z : E2 => Ψ (stereoLift z)) y) v = _
    rw [hval]
    change inner ℝ (invG (Ψ (stereoLift y))) (Ψ (fderiv ℝ stereoLift y v)) = _
    rw [heq_y]
  have hinvG_spec := contDiffAt_invGauss_and_weingarten hK_comp hK_conv h0 hcharts hKpos hu
  have hinvG_cd : ContDiffAt ℝ 1 invG u := hinvG_spec.1
  have hinvG_orth : ∀ w : E3, inner ℝ (fderiv ℝ invG u w) u = 0 := hinvG_spec.2.1
  have hinvG_wein : ∀ w v : E3, inner ℝ w u = 0 → inner ℝ v u = 0 →
      secondFF hK_comp hK_conv h0 hcharts p (fderiv ℝ invG u w) v = inner ℝ w v :=
    hinvG_spec.2.2 hu_norm
  have hinvG_comp_fd : HasFDerivAt (fun y : E2 => invG (Ψ (stereoNorth (y 0, y 1))))
      ((fderiv ℝ invG u).comp (Ψ.toContinuousLinearMap.comp
        ((projE2 0).smulRight ((2 / d) • stereoNorthE1 (x 0, x 1)) +
         (projE2 1).smulRight ((2 / d) • stereoNorthE2 (x 0, x 1))))) x := by
    have h1 := (hinvG_cd.differentiableAt (by decide)).hasFDerivAt
    have h2 := Ψ.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_stereoNorth_E2 x)
    exact h1.comp x h2
  have hH_eq : ∀ (v₁ v₂ : E2),
      iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![v₁, v₂] =
        inner ℝ (fderiv ℝ invG u
          ((v₁ 0 * (2 / d)) • b₁ + (v₁ 1 * (2 / d)) • b₂)) (Ψ (fderiv ℝ stereoLift x v₂)) +
        inner ℝ (invG u) (Ψ (((-2 * v₂ 0 * v₁ 0) + (-2 * v₂ 1 * v₁ 1)) • e3 2)) := by
    intro v₁ v₂
    rw [iteratedFDeriv_two_eq_fderiv (contDiff_stereoSupport hK_comp hK_conv h0 hcharts hKpos Ψ) x v₁ v₂]
    have hfun : (fun y : E2 => fderiv ℝ (stereoSupport K Ψ) y v₂) =
        fun y : E2 => inner ℝ (invG (Ψ (stereoNorth (y 0, y 1)))) (Ψ (fderiv ℝ stereoLift y v₂)) :=
      funext (fun y => hfderiv_w y v₂)
    rw [hfun]
    have hR_fd : HasFDerivAt (fun y : E2 => Ψ (fderiv ℝ stereoLift y v₂))
        (Ψ.toContinuousLinearMap.comp
          (((-2 * v₂ 0) • projE2 0 + (-2 * v₂ 1) • projE2 1).smulRight (e3 2))) x :=
      Ψ.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_fderiv_stereoLift x v₂)
    have hprod := hinvG_comp_fd.inner ℝ hR_fd
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, projE2, PiLp.proj_apply, smul_eq_mul,
      LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    simp only [map_add, map_smul, b₁, b₂, u, smul_smul]
    rw [add_comm]
  have he00 : e2 0 0 = 1 := by simp [e2_apply]
  have he01 : e2 0 1 = 0 := by simp [e2_apply]
  have he10 : e2 1 0 = 0 := by simp [e2_apply]
  have he11 : e2 1 1 = 1 := by simp [e2_apply]
  have hA11 : iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 0, e2 0] =
      (4 / d) * inner ℝ (fderiv ℝ invG u b₁) b₁ - 2 * inner ℝ (invG u) (Ψ (e3 2)) := by
    rw [hH_eq (e2 0) (e2 0), fderiv_stereoLift_e2_zero x, he00, he01]
    simp only [one_mul, zero_mul, zero_smul, add_zero, mul_one, mul_zero,
      map_add, map_smul, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    have ho : inner ℝ ((fderiv ℝ invG u) b₁) (Ψ (stereoNorth (x 0, x 1))) = 0 := hinvG_orth b₁
    rw [ho]
    ring
  have hA22 : iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 1, e2 1] =
      (4 / d) * inner ℝ (fderiv ℝ invG u b₂) b₂ - 2 * inner ℝ (invG u) (Ψ (e3 2)) := by
    rw [hH_eq (e2 1) (e2 1), fderiv_stereoLift_e2_one x, he10, he11]
    simp only [one_mul, zero_mul, zero_smul, zero_add, mul_one, mul_zero,
      map_add, map_smul, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    have ho : inner ℝ ((fderiv ℝ invG u) b₂) (Ψ (stereoNorth (x 0, x 1))) = 0 := hinvG_orth b₂
    rw [ho]
    ring
  have hA12 : iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 0, e2 1] =
      (4 / d) * inner ℝ (fderiv ℝ invG u b₁) b₂ := by
    rw [hH_eq (e2 0) (e2 1), fderiv_stereoLift_e2_one x, he00, he01, he10, he11]
    simp only [one_mul, zero_mul, zero_smul, add_zero, mul_one, mul_zero,
      map_add, map_smul, map_zero, inner_zero_right, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have ho : inner ℝ ((fderiv ℝ invG u) b₁) (Ψ (stereoNorth (x 0, x 1))) = 0 := hinvG_orth b₁
    rw [ho]
    ring
  set a11 : ℝ := inner ℝ (fderiv ℝ invG u b₁) b₁
  set a12 : ℝ := inner ℝ (fderiv ℝ invG u b₁) b₂
  set a21 : ℝ := inner ℝ (fderiv ℝ invG u b₂) b₁
  set a22 : ℝ := inner ℝ (fderiv ℝ invG u b₂) b₂
  set b11 : ℝ := secondFF hK_comp hK_conv h0 hcharts p b₁ b₁
  set b12 : ℝ := secondFF hK_comp hK_conv h0 hcharts p b₁ b₂
  set b22 : ℝ := secondFF hK_comp hK_conv h0 hcharts p b₂ b₂
  have hdecomp : ∀ w : E3, inner ℝ w u = 0 → w = inner ℝ w b₁ • b₁ + inner ℝ w b₂ • b₂ := by
    intro w hwu
    have h1 : inner ℝ (Ψ.symm w) (stereoNorth (x 0, x 1)) = 0 := by
      rw [← Ψ.inner_map_map, Ψ.apply_symm_apply]; exact hwu
    have h2 := congrArg Ψ (stereoNorth_orthonormal_decomp (x 0, x 1) h1)
    rw [Ψ.apply_symm_apply, map_add, map_smul, map_smul] at h2
    have hi1 : inner ℝ (Ψ.symm w) (stereoNorthE1 (x 0, x 1)) = inner ℝ w b₁ := by
      rw [← Ψ.inner_map_map, Ψ.apply_symm_apply]
    have hi2 : inner ℝ (Ψ.symm w) (stereoNorthE2 (x 0, x 1)) = inner ℝ w b₂ := by
      rw [← Ψ.inner_map_map, Ψ.apply_symm_apply]
    rwa [hi1, hi2] at h2
  have hd1 := hdecomp (fderiv ℝ invG u b₁) (hinvG_orth b₁)
  have hd2 := hdecomp (fderiv ℝ invG u b₂) (hinvG_orth b₂)
  have h11 : a11 * b11 + a12 * b12 = 1 := by
    have h := hinvG_wein b₁ b₁ hb₁u hb₁u
    rw [real_inner_self_eq_norm_sq, hb₁, one_pow] at h
    rw [hd1, secondFF_add_left, secondFF_smul_left, secondFF_smul_left,
      secondFF_symm hK_comp hK_conv h0 hcharts p b₂ b₁] at h
    exact h
  have h12 : a11 * b12 + a12 * b22 = 0 := by
    have h := hinvG_wein b₁ b₂ hb₁u hb₂u
    rw [hb₁₂] at h
    rw [hd1, secondFF_add_left, secondFF_smul_left, secondFF_smul_left] at h
    exact h
  have h21 : a21 * b11 + a22 * b12 = 0 := by
    have h := hinvG_wein b₂ b₁ hb₂u hb₁u
    rw [real_inner_comm, hb₁₂] at h
    rw [hd2, secondFF_add_left, secondFF_smul_left, secondFF_smul_left,
      secondFF_symm hK_comp hK_conv h0 hcharts p b₂ b₁] at h
    exact h
  have h22 : a21 * b12 + a22 * b22 = 1 := by
    have h := hinvG_wein b₂ b₂ hb₂u hb₂u
    rw [real_inner_self_eq_norm_sq, hb₂, one_pow] at h
    rw [hd2, secondFF_add_left, secondFF_smul_left, secondFF_smul_left] at h
    exact h
  have hKeq : gaussCurv hK_comp hK_conv h0 hcharts p = b11 * b22 - b12 ^ 2 :=
    gaussCurv_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
  have hK_pos : 0 < b11 * b22 - b12 ^ 2 := by rw [← hKeq]; exact hKpos p
  obtain ⟨ha_diff, ha_off⟩ := inverse_symm2x2_complex_hopf hK_pos h11 h12 h21 h22
  have htr11 : tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₁ = (b11 - b22) / 2 := by
    unfold tracelessFF
    rw [projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₁N,
      real_inner_self_eq_norm_sq, hb₁, one_pow, mul_one]
    have hH := secondFF_trace_eq_of_orthonormal hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N
    change b11 - halfTraceFF hK_comp hK_conv h0 hcharts p = (b11 - b22) / 2
    change b11 + b22 = 2 * halfTraceFF hK_comp hK_conv h0 hcharts p at hH
    linarith
  have htr12 : tracelessFF hK_comp hK_conv h0 hcharts p b₁ b₂ = b12 := by
    unfold tracelessFF
    rw [projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₁N,
      projTangent_eq_self_of_orth hK_comp hK_conv h0 hcharts p hb₂N,
      hb₁₂, mul_zero, sub_zero]
  rw [hKeq]
  apply Complex.ext
  · unfold complexHessian hopfComplex
    rw [hA11, hA22, htr11]
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, sub_zero, neg_zero]
    have hdiff : (4 / d) * a11 - 2 * inner ℝ (invG u) (Ψ (e3 2)) -
        ((4 / d) * a22 - 2 * inner ℝ (invG u) (Ψ (e3 2))) = (4 / d) * (a11 - a22) := by ring
    rw [hdiff, ha_diff]
    field_simp [hd_ne, hK_pos.ne']
    ring
  · unfold complexHessian hopfComplex
    rw [hA12, htr12]
    simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, zero_sub, add_zero, neg_zero]
    rw [ha_off]
    field_simp [hd_ne, hK_pos.ne']
    ring

/-- The complex Hessian of `stereoSupport K Ψ` vanishes at `x` iff the corresponding point
`invGauss (Ψ (stereoNorth (x 0, x 1)))` is an umbilic point of `frontier K`. -/
theorem complexHessian_stereoSupport_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (x : E2) :
    let u : E3 := Ψ (stereoNorth (x 0, x 1))
    let hu : u ≠ 0 := by
      intro hz; have h1 : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
    complexHessian (stereoSupport K Ψ) x = 0 ↔ IsUmbilic (frontier K) p.1 := by
  intro u hu p
  have hmaster := complexHessian_stereoSupport_eq hK_comp hK_conv h0 hcharts hKpos Ψ x
  dsimp only at hmaster
  have hd_pos : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := stereo_denom_pos (x 0, x 1)
  have hK_p : 0 < gaussCurv hK_comp hK_conv h0 hcharts p := hKpos p
  have hc_ne : (-((8 / ((1 + x 0 ^ 2 + x 1 ^ 2) * gaussCurv hK_comp hK_conv h0 hcharts p) : ℝ) : ℂ)) ≠ 0 := by
    have hpos : 0 < 8 / ((1 + x 0 ^ 2 + x 1 ^ 2) * gaussCurv hK_comp hK_conv h0 hcharts p) := by
      positivity
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = u := by
    have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu
    simpa [p, hu_norm] using h
  have hb₁ : ‖Ψ (stereoNorthE1 (x 0, x 1))‖ = 1 := by simp [norm_stereoNorthE1]
  have hb₂ : ‖Ψ (stereoNorthE2 (x 0, x 1))‖ = 1 := by simp [norm_stereoNorthE2]
  have hb₁₂ : inner ℝ (Ψ (stereoNorthE1 (x 0, x 1))) (Ψ (stereoNorthE2 (x 0, x 1))) = 0 := by
    simp [inner_stereoNorthE1_E2]
  have hb₁N : inner ℝ (Ψ (stereoNorthE1 (x 0, x 1)))
      (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoNorthE1_pos]
  have hb₂N : inner ℝ (Ψ (stereoNorthE2 (x 0, x 1)))
      (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoNorthE2_pos]
  rw [hmaster, mul_eq_zero]
  constructor
  · intro h
    rcases h with hc | hhopf
    · exact absurd hc hc_ne
    · exact (hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N).mp hhopf
  · intro humb
    exact Or.inr ((hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N).mpr humb)

/-- Multiplying a nonvanishing closed loop by a continuous strictly negative periodic real function
preserves `windingInt`. -/
lemma windingInt_neg_real_mul {c : ℝ → ℝ} {f : ℝ → ℂ}
    (hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hc_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t < 0)
    (hc_cl : c 1 = c 0)
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (hf_cl : f 1 = f 0) :
    windingInt (fun t => (c t : ℂ) * f t) = windingInt f := by
  have hcC_cont : ContinuousOn (fun t => (c t : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn hc_cont
  have hcC_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (c t : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (hc_neg t ht).ne
  have hcC_cl : (c 1 : ℂ) = (c 0 : ℂ) := by rw [hc_cl]
  have hw_c : windingInt (fun t => (c t : ℂ)) = 0 := by
    refine windingInt_eq_of_lift (θ := fun _ => Real.pi) hcC_cont hcC_ne hcC_cl ?_ (by ring)
    refine ⟨continuousOn_const, fun t ht => ?_⟩
    simp only [unitLoop, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (hc_neg t ht)]
    rw [Complex.exp_mul_I]
    have hcos : Complex.cos (Real.pi : ℂ) = -1 := by
      rw [← Complex.ofReal_cos, Real.cos_pi]; simp
    have hsin : Complex.sin (Real.pi : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_pi]; simp
    rw [hcos, hsin, zero_mul, add_zero]
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (hc_neg t ht).ne))]
    push_cast
    ring
  rw [windingInt_mul hcC_cont hcC_ne hcC_cl hf_cont hf_ne hf_cl, hw_c, zero_add]

/-- Rouché winding lemma: if `‖f t - g t‖ < ‖g t‖` for all `t ∈ [0, 1]`, then `f` and `g`
have the same winding number. -/
theorem windingInt_eq_of_norm_sub_lt {f g : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_cl : f 1 = f 0)
    (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_cl : g 1 = g 0)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t - g t‖ < ‖g t‖) :
    windingInt f = windingInt g := by
  let H : ℝ × ℝ → ℂ := fun st => ((1 - st.1 : ℝ) : ℂ) * f st.2 + (st.1 : ℂ) * g st.2
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun st : ℝ × ℝ => ((1 - st.1 : ℝ) : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
    have h2 : ContinuousOn (fun st : ℝ × ℝ => (st.1 : ℂ))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn
    have h3 : ContinuousOn (fun st : ℝ × ℝ => f st.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hf_cont.comp continuous_snd.continuousOn (fun _ h => h.2)
    have h4 : ContinuousOn (fun st : ℝ × ℝ => g st.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hg_cont.comp continuous_snd.continuousOn (fun _ h => h.2)
    exact (h1.mul h3).add (h2.mul h4)
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0 := by
    intro s hs t ht hz
    have hrewrite : H (s, t) - g t = ((1 - s : ℝ) : ℂ) * (f t - g t) := by
      dsimp only [H]
      push_cast
      ring
    have hnorm : ‖g t‖ = ‖H (s, t) - g t‖ := by rw [hz, zero_sub, norm_neg]
    rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hs.2)] at hnorm
    have hle : (1 - s) * ‖f t - g t‖ ≤ 1 * ‖f t - g t‖ :=
      mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
    linarith [hdom t ht]
  have hH_cl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
    intro s _
    dsimp only [H]
    rw [hf_cl, hg_cl]
  have hhom := windingInt_homotopic hH_cont hH_ne hH_cl
  have h0 : (fun t => H (0, t)) = f := by funext t; simp [H]
  have h1 : (fun t => H (1, t)) = g := by funext t; simp [H]
  rw [h0, h1] at hhom
  exact hhom

/-- Southern stereographic Hopf differential pulled back along the inverse Gauss map (for `K > 0`). -/
noncomputable def hopfGaussSouth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) : ℂ :=
  let u : E3 := Ψ (stereoSouth xy)
  let hu : u ≠ 0 := by
    intro hz; have h1 : ‖u‖ = 1 := by simp [u, norm_stereoSouth]
    rw [hz, norm_zero] at h1; norm_num at h1
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
  hopfComplex hK_comp hK_conv h0 hcharts p
    (Ψ (stereoSouthE1 xy)) (Ψ (stereoSouthE2 xy))

/-- Northern stereographic Hopf differential pulled back along the inverse Gauss map (for `K > 0`). -/
noncomputable def hopfGaussNorth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) : ℂ :=
  let u : E3 := Ψ (stereoNorth xy)
  let hu : u ≠ 0 := by
    intro hz; have h1 : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
    rw [hz, norm_zero] at h1; norm_num at h1
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
  hopfComplex hK_comp hK_conv h0 hcharts p
    (Ψ (stereoNorthE1 xy)) (Ψ (stereoNorthE2 xy))

lemma continuous_hopfGaussSouth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ) := by
  let p_of : ℝ × ℝ → frontier K := fun xy =>
    ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoSouth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos (by
        intro hz; have h1 : ‖Ψ (stereoSouth xy)‖ = 1 := by simp [norm_stereoSouth]
        rw [hz, norm_zero] at h1; norm_num at h1)⟩
  have hp_cont : Continuous p_of := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro xy
    have hne : Ψ (stereoSouth xy) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoSouth xy)‖ = 1 := by simp [norm_stereoSouth]
      rw [hz, norm_zero] at h1; norm_num at h1
    have hg : Continuous (fun z : ℝ × ℝ => Ψ (stereoSouth z)) :=
      Ψ.continuous.comp continuous_stereoSouth
    have hcomp : ContinuousAt (invGauss hK_comp hK_conv h0 hcharts hKpos ∘ fun z => Ψ (stereoSouth z)) xy :=
      ContinuousAt.comp (f := fun z => Ψ (stereoSouth z))
        (continuousAt_invGauss hK_comp hK_conv h0 hcharts hKpos hne) (hg.continuousAt (x := xy))
    exact hcomp
  have he1 : Continuous (fun xy : ℝ × ℝ => Ψ (stereoSouthE1 xy)) :=
    Ψ.continuous.comp continuous_stereoSouthE1
  have he2 : Continuous (fun xy : ℝ × ℝ => Ψ (stereoSouthE2 xy)) :=
    Ψ.continuous.comp continuous_stereoSouthE2
  have hre := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp_cont.prodMk (he1.prodMk he1))
  have him := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp_cont.prodMk (he1.prodMk he2))
  have htot := (Complex.continuous_ofReal.comp hre).sub
    ((Complex.continuous_ofReal.comp him).mul (continuous_const : Continuous fun _ : ℝ × ℝ => Complex.I))
  refine htot.congr (fun xy => ?_)
  rfl

lemma continuous_hopfGaussNorth {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) :
    Continuous (hopfGaussNorth hK_comp hK_conv h0 hcharts hKpos Ψ) := by
  let p_of : ℝ × ℝ → frontier K := fun xy =>
    ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos (by
        intro hz; have h1 : ‖Ψ (stereoNorth xy)‖ = 1 := by simp [norm_stereoNorth]
        rw [hz, norm_zero] at h1; norm_num at h1)⟩
  have hp_cont : Continuous p_of := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro xy
    have hne : Ψ (stereoNorth xy) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoNorth xy)‖ = 1 := by simp [norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    have hg : Continuous (fun z : ℝ × ℝ => Ψ (stereoNorth z)) :=
      Ψ.continuous.comp continuous_stereoNorth
    have hcomp : ContinuousAt (invGauss hK_comp hK_conv h0 hcharts hKpos ∘ fun z => Ψ (stereoNorth z)) xy :=
      ContinuousAt.comp (f := fun z => Ψ (stereoNorth z))
        (continuousAt_invGauss hK_comp hK_conv h0 hcharts hKpos hne) (hg.continuousAt (x := xy))
    exact hcomp
  have he1 : Continuous (fun xy : ℝ × ℝ => Ψ (stereoNorthE1 xy)) :=
    Ψ.continuous.comp continuous_stereoNorthE1
  have he2 : Continuous (fun xy : ℝ × ℝ => Ψ (stereoNorthE2 xy)) :=
    Ψ.continuous.comp continuous_stereoNorthE2
  have hre := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp_cont.prodMk (he1.prodMk he1))
  have him := (continuous_tracelessFF hK_comp hK_conv h0 hcharts).comp (hp_cont.prodMk (he1.prodMk he2))
  have htot := (Complex.continuous_ofReal.comp hre).sub
    ((Complex.continuous_ofReal.comp him).mul (continuous_const : Continuous fun _ : ℝ × ℝ => Complex.I))
  refine htot.congr (fun xy => ?_)
  rfl

lemma hopfGaussSouth_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) :
    hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ xy = 0 ↔
      IsUmbilic (frontier K) (invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoSouth xy))) := by
  let u : E3 := Ψ (stereoSouth xy)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_stereoSouth]
  have hu : u ≠ 0 := by intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = u := by
    have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu
    simpa [p, hu_norm] using h
  have hb₁ : ‖Ψ (stereoSouthE1 xy)‖ = 1 := by simp [norm_stereoSouthE1]
  have hb₂ : ‖Ψ (stereoSouthE2 xy)‖ = 1 := by simp [norm_stereoSouthE2]
  have hb₁₂ : inner ℝ (Ψ (stereoSouthE1 xy)) (Ψ (stereoSouthE2 xy)) = 0 := by
    simp [inner_stereoSouthE1_E2]
  have hb₁N : inner ℝ (Ψ (stereoSouthE1 xy)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoSouthE1_pos]
  have hb₂N : inner ℝ (Ψ (stereoSouthE2 xy)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoSouthE2_pos]
  exact hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N

lemma hopfGaussNorth_eq_zero_iff {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (xy : ℝ × ℝ) :
    hopfGaussNorth hK_comp hK_conv h0 hcharts hKpos Ψ xy = 0 ↔
      IsUmbilic (frontier K) (invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth xy))) := by
  let u : E3 := Ψ (stereoNorth xy)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
  have hu : u ≠ 0 := by intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = u := by
    have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu
    simpa [p, hu_norm] using h
  have hb₁ : ‖Ψ (stereoNorthE1 xy)‖ = 1 := by simp [norm_stereoNorthE1]
  have hb₂ : ‖Ψ (stereoNorthE2 xy)‖ = 1 := by simp [norm_stereoNorthE2]
  have hb₁₂ : inner ℝ (Ψ (stereoNorthE1 xy)) (Ψ (stereoNorthE2 xy)) = 0 := by
    simp [inner_stereoNorthE1_E2]
  have hb₁N : inner ℝ (Ψ (stereoNorthE1 xy)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoNorthE1_pos]
  have hb₂N : inner ℝ (Ψ (stereoNorthE2 xy)) (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [u, inner_stereoNorthE2_pos]
  exact hopfComplex_eq_zero_iff hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N

/-- Exact equator transition for `hopfGaussSouth` and `hopfGaussNorth`. -/
theorem hopfGaussSouth_circle_eq {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (Ψ : E3 ≃ₗᵢ[ℝ] E3) (θ : ℝ) :
    hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ (Real.cos θ, Real.sin θ) =
      Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) *
        hopfGaussNorth hK_comp hK_conv h0 hcharts hKpos Ψ (Real.cos θ, Real.sin θ) := by
  let xy : ℝ × ℝ := (Real.cos θ, Real.sin θ)
  have hpt : stereoSouth xy = stereoNorth xy := stereoSouth_eq_stereoNorth_circle θ
  let u : E3 := Ψ (stereoNorth xy)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_stereoNorth]
  have hu : u ≠ 0 := by intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
  let p : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos u,
    invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu⟩
  have hNp : outwardNormal hK_comp hK_conv h0 hcharts p = u := by
    have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu
    simpa [p, hu_norm] using h
  let b₁ : E3 := Ψ (stereoNorthE1 xy)
  let b₂ : E3 := Ψ (stereoNorthE2 xy)
  have hb₁ : ‖b₁‖ = 1 := by simp [b₁, norm_stereoNorthE1]
  have hb₂ : ‖b₂‖ = 1 := by simp [b₂, norm_stereoNorthE2]
  have hb₁₂ : inner ℝ b₁ b₂ = 0 := by simp [b₁, b₂, inner_stereoNorthE1_E2]
  have hb₁N : inner ℝ b₁ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [b₁, u, inner_stereoNorthE1_pos]
  have hb₂N : inner ℝ b₂ (outwardNormal hK_comp hK_conv h0 hcharts p) = 0 := by
    rw [hNp]; simp [b₂, u, inner_stereoNorthE2_pos]
  have htr1 : Ψ (stereoSouthE1 xy) =
      Real.cos (Real.pi + 2 * θ) • b₁ + Real.sin (Real.pi + 2 * θ) • b₂ := by
    rw [stereoSouthE1_circle_eq θ, map_add, map_smul, map_smul]
  have htr2 : Ψ (stereoSouthE2 xy) =
      (-Real.sin (Real.pi + 2 * θ)) • b₁ + Real.cos (Real.pi + 2 * θ) • b₂ := by
    rw [stereoSouthE2_circle_eq θ, map_add, map_smul, map_smul]
  have hLHS : hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ xy =
      hopfComplex hK_comp hK_conv h0 hcharts p (Ψ (stereoSouthE1 xy)) (Ψ (stereoSouthE2 xy)) := by
    unfold hopfGaussSouth
    simp only [hpt, u, p]
  rw [hLHS, htr1, htr2, hopfComplex_rotate hK_comp hK_conv h0 hcharts p hb₁ hb₂ hb₁₂ hb₁N hb₂N]
  have hexp : Complex.exp (((2 * (Real.pi + 2 * θ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((4 * θ : ℝ) : ℂ) * Complex.I) := by
    have h1 : ((2 * (Real.pi + 2 * θ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi : ℝ) : ℂ) * Complex.I + ((4 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 :=
      (exp_real_mul_I_eq_one_iff (2 * Real.pi)).mpr ⟨1, by ring⟩
    rw [h2pi, one_mul]
  rw [hexp]
  rfl

/-- If `p₀` is the sole umbilic point of a strictly convex (`K > 0`) compact `C²` body with
`0 ∈ interior K`, and `Ψ (e3 2) = outwardNormal p₀`, then `complexHessian (stereoSupport K Ψ)`
is nonvanishing on `E2 \ {0}` and has winding number `-4` around EVERY circle of radius `r > 0`. -/
theorem windingInt_complexHessian_stereoSupport_sole_umbilic {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    {p₀ : frontier K} (hsole : ∀ q : frontier K, q ≠ p₀ → ¬ IsUmbilic (frontier K) q.1)
    {Ψ : E3 ≃ₗᵢ[ℝ] E3} (hΨ : Ψ (e3 2) = outwardNormal hK_comp hK_conv h0 hcharts p₀) :
    (∀ x : E2, x ≠ 0 → complexHessian (stereoSupport K Ψ) x ≠ 0) ∧
    (∀ r : ℝ, 0 < r →
      windingInt (fun t => complexHessian (stereoSupport K Ψ) (r • circleVec (2 * Real.pi * t))) = -4) := by
  let fS := hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ
  let fN := hopfGaussNorth hK_comp hK_conv h0 hcharts hKpos Ψ
  have hS_ne_p₀ : ∀ xy : ℝ × ℝ, xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 →
      invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoSouth xy)) ≠ p₀.1 := by
    intro xy hxy heq
    have hu_norm : ‖Ψ (stereoSouth xy)‖ = 1 := by simp [norm_stereoSouth]
    have hu_ne : Ψ (stereoSouth xy) ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
    let q : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoSouth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu_ne⟩
    have hqp : q = p₀ := Subtype.ext heq
    have hNq : outwardNormal hK_comp hK_conv h0 hcharts q = Ψ (stereoSouth xy) := by
      have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu_ne
      simpa [q, hu_norm] using h
    rw [hqp, ← hΨ] at hNq
    have h2 : stereoSouth xy = e3 2 := Ψ.injective hNq.symm
    have h3 := congrArg (fun v : E3 => v 2) h2
    simp only [stereoSouth, vec3_apply_two, e3_apply, ↓reduceIte] at h3
    have hd : 0 < 1 + xy.1 ^ 2 + xy.2 ^ 2 := stereo_denom_pos xy
    have hle : (xy.1 ^ 2 + xy.2 ^ 2 - 1) / (1 + xy.1 ^ 2 + xy.2 ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    linarith
  have hN_ne_p₀ : ∀ xy : ℝ × ℝ, 0 < xy.1 ^ 2 + xy.2 ^ 2 →
      invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth xy)) ≠ p₀.1 := by
    intro xy hxy heq
    have hu_norm : ‖Ψ (stereoNorth xy)‖ = 1 := by simp [norm_stereoNorth]
    have hu_ne : Ψ (stereoNorth xy) ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hu_norm; norm_num at hu_norm
    let q : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu_ne⟩
    have hqp : q = p₀ := Subtype.ext heq
    have hNq : outwardNormal hK_comp hK_conv h0 hcharts q = Ψ (stereoNorth xy) := by
      have h := outwardNormal_invGauss hK_comp hK_conv h0 hcharts hKpos hu_ne
      simpa [q, hu_norm] using h
    rw [hqp, ← hΨ] at hNq
    have h2 : stereoNorth xy = e3 2 := Ψ.injective hNq.symm
    have h3 := congrArg (fun v : E3 => v 2) h2
    simp only [stereoNorth, vec3_apply_two, e3_apply, ↓reduceIte] at h3
    have hd : 0 < 1 + xy.1 ^ 2 + xy.2 ^ 2 := stereo_denom_pos xy
    have hlt : (1 - xy.1 ^ 2 - xy.2 ^ 2) / (1 + xy.1 ^ 2 + xy.2 ^ 2) < 1 := by
      rw [div_lt_one hd]; linarith
    linarith
  have hfS_ne : ∀ xy : ℝ × ℝ, xy.1 ^ 2 + xy.2 ^ 2 ≤ 1 → fS xy ≠ 0 := by
    intro xy hxy hzero
    have hu := (hopfGaussSouth_eq_zero_iff hK_comp hK_conv h0 hcharts hKpos Ψ xy).mp hzero
    have hu_ne : Ψ (stereoSouth xy) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoSouth xy)‖ = 1 := by simp [norm_stereoSouth]
      rw [hz, norm_zero] at h1; norm_num at h1
    let q : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoSouth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu_ne⟩
    exact hsole q (fun h => hS_ne_p₀ xy hxy (congrArg Subtype.val h)) hu
  have hfN_ne : ∀ xy : ℝ × ℝ, 0 < xy.1 ^ 2 + xy.2 ^ 2 → fN xy ≠ 0 := by
    intro xy hxy hzero
    have hu := (hopfGaussNorth_eq_zero_iff hK_comp hK_conv h0 hcharts hKpos Ψ xy).mp hzero
    have hu_ne : Ψ (stereoNorth xy) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoNorth xy)‖ = 1 := by simp [norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    let q : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth xy)),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu_ne⟩
    exact hsole q (fun h => hN_ne_p₀ xy hxy (congrArg Subtype.val h)) hu
  have hCH_ne : ∀ x : E2, x ≠ 0 → complexHessian (stereoSupport K Ψ) x ≠ 0 := by
    intro x hx hzero
    have humb := (complexHessian_stereoSupport_eq_zero_iff hK_comp hK_conv h0 hcharts hKpos Ψ x).mp hzero
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      apply hx; ext i; fin_cases i <;> simpa using (by first | exact hx0 | exact hx1)
    have hu_ne : Ψ (stereoNorth (x 0, x 1)) ≠ 0 := by
      intro hz; have h1 : ‖Ψ (stereoNorth (x 0, x 1))‖ = 1 := by simp [norm_stereoNorth]
      rw [hz, norm_zero] at h1; norm_num at h1
    let q : frontier K := ⟨invGauss hK_comp hK_conv h0 hcharts hKpos (Ψ (stereoNorth (x 0, x 1))),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos hu_ne⟩
    exact hsole q (fun h => hN_ne_p₀ (x 0, x 1) hpos (congrArg Subtype.val h)) humb
  refine ⟨hCH_ne, ?_⟩
  have hwS : windingInt (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = 0 :=
    windingInt_eq_zero_of_disk (continuous_hopfGaussSouth hK_comp hK_conv h0 hcharts hKpos Ψ).continuousOn hfS_ne
  let e4 : ℝ → ℂ := fun t => Complex.exp ((((4 : ℤ) : ℝ) * (2 * Real.pi) * t : ℝ) * Complex.I)
  have hloop_eq : (fun t => fS (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) =
      fun t => e4 t * fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
    funext t
    have h := hopfGaussSouth_circle_eq hK_comp hK_conv h0 hcharts hKpos Ψ (2 * Real.pi * t)
    have harg : (4 * (2 * Real.pi * t) : ℝ) = ((4 : ℤ) : ℝ) * (2 * Real.pi) * t := by push_cast; ring
    simpa [fS, fN, e4, harg] using h
  have he4_cont : ContinuousOn e4 (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)).continuousOn
  have he4_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, e4 t ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have he4_cl : e4 1 = e4 0 := by
    simp only [e4, mul_one, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact (exp_real_mul_I_eq_one_iff (((4 : ℤ) : ℝ) * (2 * Real.pi))).mpr ⟨4, rfl⟩
  have hloopN_cont : ContinuousOn
      (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) (Set.Icc (0 : ℝ) 1) :=
    ((continuous_hopfGaussNorth hK_comp hK_conv h0 hcharts hKpos Ψ).comp
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hloopN_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) ≠ 0 := fun t _ =>
    hfN_ne _ (by rw [Real.cos_sq_add_sin_sq]; norm_num)
  have hloopN_cl : fN (Real.cos (2 * Real.pi * 1), Real.sin (2 * Real.pi * 1)) =
      fN (Real.cos (2 * Real.pi * 0), Real.sin (2 * Real.pi * 0)) := by
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hwN1 : windingInt (fun t => fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) = -4 := by
    rw [hloop_eq, windingInt_mul he4_cont he4_ne he4_cl hloopN_cont hloopN_ne hloopN_cl,
      windingInt_exp_int 4] at hwS
    omega
  have hwCH1 : windingInt (fun t => complexHessian (stereoSupport K Ψ) (circleVec (2 * Real.pi * t))) = -4 := by
    let p_of : ℝ → frontier K := fun t =>
      ⟨invGauss hK_comp hK_conv h0 hcharts hKpos
        (Ψ (stereoNorth (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))),
      invGauss_mem_frontier hK_comp hK_conv h0 hcharts hKpos (by
        intro hz; have h1 : ‖Ψ (stereoNorth (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))‖ = 1 := by
          simp [norm_stereoNorth]
        rw [hz, norm_zero] at h1; norm_num at h1)⟩
    let c : ℝ → ℝ := fun t =>
      -(8 / ((1 + (Real.cos (2 * Real.pi * t)) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2) *
        gaussCurv hK_comp hK_conv h0 hcharts (p_of t)))
    have hfun : (fun t => complexHessian (stereoSupport K Ψ) (circleVec (2 * Real.pi * t))) =
        fun t => (c t : ℂ) * fN (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
      funext t
      have hm := complexHessian_stereoSupport_eq hK_comp hK_conv h0 hcharts hKpos Ψ
        (circleVec (2 * Real.pi * t))
      have hc0 : circleVec (2 * Real.pi * t) 0 = Real.cos (2 * Real.pi * t) := by
        simp [circleVec, e2_apply]
      have hc1 : circleVec (2 * Real.pi * t) 1 = Real.sin (2 * Real.pi * t) := by
        simp [circleVec, e2_apply]
      simpa [c, p_of, fN, hopfGaussNorth, hc0, hc1] using hm
    have hc_cont : ContinuousOn c (Set.Icc (0 : ℝ) 1) := by
      have hcirc : Continuous (fun t : ℝ => (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      have hp_cont : Continuous p_of := by
        apply Continuous.subtype_mk
        rw [continuous_iff_continuousAt]
        intro t
        have hne : Ψ (stereoNorth (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))) ≠ 0 := by
          intro hz; have h1 : ‖Ψ (stereoNorth (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)))‖ = 1 := by
            simp [norm_stereoNorth]
          rw [hz, norm_zero] at h1; norm_num at h1
        have hg : Continuous (fun s : ℝ => Ψ (stereoNorth (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)))) :=
          Ψ.continuous.comp (continuous_stereoNorth.comp hcirc)
        have hcomp : ContinuousAt (invGauss hK_comp hK_conv h0 hcharts hKpos ∘
            fun s => Ψ (stereoNorth (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)))) t :=
          ContinuousAt.comp (f := fun s => Ψ (stereoNorth (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))))
            (continuousAt_invGauss hK_comp hK_conv h0 hcharts hKpos hne) (hg.continuousAt (x := t))
        exact hcomp
      have hK_cont : Continuous (fun t : ℝ => gaussCurv hK_comp hK_conv h0 hcharts (p_of t)) :=
        (continuous_gaussCurv hK_comp hK_conv h0 hcharts).comp hp_cont
      have hden_cont : Continuous (fun t : ℝ =>
          (1 + (Real.cos (2 * Real.pi * t)) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2) *
          gaussCurv hK_comp hK_conv h0 hcharts (p_of t)) :=
        ((continuous_const.add ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2)).add
          ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)).mul hK_cont
      have hden_ne : ∀ t : ℝ,
          (1 + (Real.cos (2 * Real.pi * t)) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2) *
          gaussCurv hK_comp hK_conv h0 hcharts (p_of t) ≠ 0 := by
        intro t
        have h1 : 0 < 1 + (Real.cos (2 * Real.pi * t)) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2 :=
          stereo_denom_pos (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))
        have h2 := hKpos (p_of t)
        positivity
      exact (continuous_const.div hden_cont hden_ne).neg.continuousOn
    have hc_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t < 0 := by
      intro t _
      dsimp only [c]
      have h1 : 0 < 1 + (Real.cos (2 * Real.pi * t)) ^ 2 + (Real.sin (2 * Real.pi * t)) ^ 2 :=
        stereo_denom_pos (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t))
      have h2 := hKpos (p_of t)
      linarith [div_pos (by norm_num : (0 : ℝ) < 8) (mul_pos h1 h2)]
    have hc_cl : c 1 = c 0 := by
      simp [c, p_of, Real.cos_two_pi, Real.sin_two_pi]
    rw [hfun, windingInt_neg_real_mul hc_cont hc_neg hc_cl hloopN_cont hloopN_ne hloopN_cl, hwN1]
  intro r hr
  have hw_cont : Continuous (complexHessian (stereoSupport K Ψ)) := by
    have hcd := contDiff_stereoSupport hK_comp hK_conv h0 hcharts hKpos Ψ
    have h2 : Continuous (iteratedFDeriv ℝ 2 (stereoSupport K Ψ)) :=
      hcd.continuous_iteratedFDeriv (by decide)
    have h00 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 0, e2 0]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 0]).continuous.comp h2
    have h11 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 1, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 1, e2 1]).continuous.comp h2
    have h01 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 (stereoSupport K Ψ) x ![e2 0, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 1]).continuous.comp h2
    exact (Complex.continuous_ofReal.comp (h00.sub h11)).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul h01)).mul continuous_const)
  let H : ℝ × ℝ → ℂ := fun st =>
    complexHessian (stereoSupport K Ψ) (((1 - st.1) * r + st.1) • circleVec (2 * Real.pi * st.2))
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hρ : Continuous (fun st : ℝ × ℝ => (1 - st.1) * r + st.1) :=
      ((continuous_const.sub continuous_fst).mul continuous_const).add continuous_fst
    have hc : Continuous (fun st : ℝ × ℝ => circleVec (2 * Real.pi * st.2)) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_snd)).smul continuous_const).add
        ((Real.continuous_sin.comp (continuous_const.mul continuous_snd)).smul continuous_const)
    exact (hw_cont.comp (hρ.smul hc)).continuousOn
  have hH_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, H (s, t) ≠ 0 := by
    intro s hs t _
    apply hCH_ne
    have hρ_pos : 0 < (1 - s) * r + s := by
      by_cases hs0 : s = 0
      · subst hs0; linarith
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        nlinarith [hs.2, hr]
    intro hz
    have h0' : (((1 - s) * r + s) • circleVec (2 * Real.pi * t)) 0 = 0 := by rw [hz]; rfl
    have h1' : (((1 - s) * r + s) • circleVec (2 * Real.pi * t)) 1 = 0 := by rw [hz]; rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [PiLp.smul_apply, smul_eq_mul, circleVec, PiLp.add_apply, e2_apply,
      Fin.zero_ne_one, h10, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0' h1'
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    have hc0 : Real.cos (2 * Real.pi * t) = 0 := (mul_eq_zero.mp h0').resolve_left hρ_pos.ne'
    have hs0 : Real.sin (2 * Real.pi * t) = 0 := (mul_eq_zero.mp h1').resolve_left hρ_pos.ne'
    rw [hc0, hs0] at hcs; norm_num at hcs
  have hH_cl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := by
    intro s _
    simp [H, circleVec, Real.cos_two_pi, Real.sin_two_pi]
  have hhom := windingInt_homotopic hH_cont hH_ne hH_cl
  have h0_eq : (fun t => H (0, t)) =
      fun t => complexHessian (stereoSupport K Ψ) (r • circleVec (2 * Real.pi * t)) := by
    funext t; simp [H]
  have h1_eq : (fun t => H (1, t)) =
      fun t => complexHessian (stereoSupport K Ψ) (circleVec (2 * Real.pi * t)) := by
    funext t; simp [H]
  rw [h0_eq, h1_eq, hwCH1] at hhom
  exact hhom

/-- Scaling identity for `complexHessian` under dilation `x ↦ r • x`. -/
lemma complexHessian_comp_smul {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) (r : ℝ) (x : E2) :
    complexHessian (fun y => f (r • y)) x = ((r ^ 2 : ℝ) : ℂ) * complexHessian f (r • x) := by
  have hL : ∀ u v : E2, iteratedFDeriv ℝ 2 (fun y => f (r • y)) x ![u, v] =
      r ^ 2 * iteratedFDeriv ℝ 2 f (r • x) ![u, v] := by
    intro u v
    have hcd : ContDiff ℝ 2 (fun y : E2 => f (r • y)) :=
      hf.comp (contDiff_id.const_smul r)
    rw [iteratedFDeriv_two_eq_fderiv hcd x u v, iteratedFDeriv_two_eq_fderiv hf (r • x) u v]
    have hfd1 : ∀ y : E2, fderiv ℝ (fun z : E2 => f (r • z)) y v = r * fderiv ℝ f (r • y) v := by
      intro y
      have h1 : HasFDerivAt (fun z : E2 => r • z) (r • ContinuousLinearMap.id ℝ E2) y :=
        (r • ContinuousLinearMap.id ℝ E2).hasFDerivAt
      have h2 := ((hf.differentiable (by decide) (r • y)).hasFDerivAt).comp y h1
      change (fderiv ℝ (f ∘ HSMul.hSMul r) y) v = _
      rw [h2.fderiv]
      simp [smul_eq_mul]
    have hfun : (fun y : E2 => fderiv ℝ (fun z : E2 => f (r • z)) y v) =
        fun y : E2 => r * fderiv ℝ f (r • y) v := funext hfd1
    rw [hfun]
    have hg_cd : ContDiff ℝ 1 (fun y : E2 => fderiv ℝ f y v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right (m := 1) (by decide))
    have hg_d : HasFDerivAt (fun y : E2 => fderiv ℝ f y v)
        (fderiv ℝ (fun y : E2 => fderiv ℝ f y v) (r • x)) (r • x) :=
      (hg_cd.differentiable (by decide) (r • x)).hasFDerivAt
    have h1 : HasFDerivAt (fun y : E2 => r • y) (r • ContinuousLinearMap.id ℝ E2) x :=
      (r • ContinuousLinearMap.id ℝ E2).hasFDerivAt
    have hcomp := (hg_d.comp x h1).const_mul r
    change (fderiv ℝ (fun y => r * ((fun z => (fderiv ℝ f z) v) ∘ HSMul.hSMul r) y) x) u = _
    rw [hcomp.fderiv]
    simp [smul_eq_mul]
    ring
  unfold complexHessian
  rw [hL (e2 0) (e2 0), hL (e2 1) (e2 1), hL (e2 0) (e2 1)]
  push_cast
  ring

/-- Homogeneous Loewner obstruction on ANY circle of radius `r > 0`. -/
theorem windingInt_complexHessian_homog_radius_ge_neg_two {P : E2 → ℝ} {d r : ℝ}
    (hP : ContDiff ℝ 2 P) (hd : 2 ≤ d) (hr : 0 < r)
    (hhom : ∀ (t : ℝ), 0 < t → ∀ x : E2, P (t • x) = t ^ d * P x)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, complexHessian P (r • circleVec (2 * Real.pi * t)) ≠ 0) :
    -2 ≤ windingInt (fun t => complexHessian P (r • circleVec (2 * Real.pi * t))) := by
  let Q : E2 → ℝ := fun x => P (r • x)
  have hQ_cd : ContDiff ℝ 2 Q := hP.comp (contDiff_id.const_smul r)
  have hQ_hom : ∀ (t : ℝ), 0 < t → ∀ x : E2, Q (t • x) = t ^ d * Q x := by
    intro t ht x
    dsimp only [Q]
    rw [smul_comm, hhom t ht (r • x)]
  have hQ_eq : ∀ x : E2, complexHessian Q x = ((r ^ 2 : ℝ) : ℂ) * complexHessian P (r • x) :=
    fun x => complexHessian_comp_smul hP r x
  have hQ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, complexHessian Q (circleVec (2 * Real.pi * t)) ≠ 0 := by
    intro t ht
    rw [hQ_eq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')) (hne t ht)
  have hge := windingInt_complexHessian_homog_ge_neg_two hd hQ_cd hQ_hom hQ_ne
  have hP_cont : Continuous (complexHessian P) := by
    have h2 : Continuous (iteratedFDeriv ℝ 2 P) := hP.continuous_iteratedFDeriv (by decide)
    have h00 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 P x ![e2 0, e2 0]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 0]).continuous.comp h2
    have h11 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 P x ![e2 1, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 1, e2 1]).continuous.comp h2
    have h01 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 P x ![e2 0, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 1]).continuous.comp h2
    exact (Complex.continuous_ofReal.comp (h00.sub h11)).sub
      ((Complex.continuous_ofReal.comp (continuous_const.mul h01)).mul continuous_const)
  have hf_cont : ContinuousOn (fun t => complexHessian P (r • circleVec (2 * Real.pi * t)))
      (Set.Icc (0 : ℝ) 1) := by
    have hmap : Continuous (fun t : ℝ => r • circleVec (2 * Real.pi * t)) := by
      unfold circleVec
      have h1 : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t) • e2 0) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const
      have h2 : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t) • e2 1) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const
      exact (continuous_const : Continuous fun _ : ℝ => r).smul (h1.add h2)
    exact (hP_cont.comp hmap).continuousOn
  have hf_cl : complexHessian P (r • circleVec (2 * Real.pi * 1)) =
      complexHessian P (r • circleVec (2 * Real.pi * 0)) := by
    simp [circleVec, Real.cos_two_pi, Real.sin_two_pi]
  have hfun : (fun t => complexHessian Q (circleVec (2 * Real.pi * t))) =
      fun t => ((r ^ 2 : ℝ) : ℂ) * complexHessian P (r • circleVec (2 * Real.pi * t)) :=
    funext (fun t => hQ_eq _)
  rw [hfun, windingInt_mul continuousOn_const
      (fun _ _ => Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')) rfl hf_cont hne hf_cl,
    windingInt_const (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hr.ne')), zero_add] at hge
  exact hge

/-- UNCONDITIONAL Carathéodory theorem for strictly convex (`K > 0`) compact `C²` bodies whose
stereographic support potential at every umbilic admits a dominating homogeneous `C²` approximation
on some circle of radius `r > 0` (covering all real-analytic strictly convex bodies and all
finite-order nondegenerate umbilic jets). -/
theorem caratheodory_of_gaussCurv_pos_and_homog_leading {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p)
    (hlead : ∀ (p₀ : frontier K), IsUmbilic (frontier K) p₀.1 →
      ∀ (Ψ : E3 ≃ₗᵢ[ℝ] E3), Ψ (e3 2) = outwardNormal hK_comp hK_conv h0 hcharts p₀ →
      ∃ (r d : ℝ) (P : E2 → ℝ), 0 < r ∧ 2 ≤ d ∧ ContDiff ℝ 2 P ∧
        (∀ t : ℝ, 0 < t → ∀ x : E2, P (t • x) = t ^ d * P x) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖complexHessian (stereoSupport K Ψ) (r • circleVec (2 * Real.pi * t)) -
            complexHessian P (r • circleVec (2 * Real.pi * t))‖ <
          ‖complexHessian P (r • circleVec (2 * Real.pi * t))‖) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q := by
  obtain ⟨p₀_val, hp₀_mem, hp₀_umb⟩ := exists_umbilic_of_zero_mem_interior hK_comp hK_conv h0 hcharts
  let p₀ : frontier K := ⟨p₀_val, hp₀_mem⟩
  by_contra hno
  have hsole : ∀ q : frontier K, q ≠ p₀ → ¬ IsUmbilic (frontier K) q.1 := by
    intro q hqp hqumb
    apply hno
    exact ⟨p₀.1, p₀.2, q.1, q.2, fun h => hqp (Subtype.ext h.symm), hp₀_umb, hqumb⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isometry_e3_two_eq (norm_outwardNormal hK_comp hK_conv h0 hcharts p₀)
  obtain ⟨_, hwind⟩ := windingInt_complexHessian_stereoSupport_sole_umbilic
    hK_comp hK_conv h0 hcharts hKpos hsole hΨ
  obtain ⟨r, d, P, hr, hd, hP_cd, hP_hom, hdom⟩ := hlead p₀ hp₀_umb Ψ hΨ
  have hw4 : windingInt (fun t => complexHessian (stereoSupport K Ψ) (r • circleVec (2 * Real.pi * t))) = -4 :=
    hwind r hr
  have hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, complexHessian P (r • circleVec (2 * Real.pi * t)) ≠ 0 := by
    intro t ht hz
    have h := hdom t ht
    rw [hz, norm_zero] at h
    linarith [norm_nonneg (complexHessian (stereoSupport K Ψ) (r • circleVec (2 * Real.pi * t)) - 0)]
  have hge := windingInt_complexHessian_homog_radius_ge_neg_two hP_cd hd hr hP_hom hP_ne
  have hcont_of_cd : ∀ {f : E2 → ℝ}, ContDiff ℝ 2 f →
      ContinuousOn (fun t => complexHessian f (r • circleVec (2 * Real.pi * t))) (Set.Icc (0 : ℝ) 1) := by
    intro f hf
    have h2 : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by decide)
    have h00 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 f x ![e2 0, e2 0]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 0]).continuous.comp h2
    have h11 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 f x ![e2 1, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 1, e2 1]).continuous.comp h2
    have h01 : Continuous (fun x : E2 => iteratedFDeriv ℝ 2 f x ![e2 0, e2 1]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ ![e2 0, e2 1]).continuous.comp h2
    have hCH : Continuous (complexHessian f) :=
      (Complex.continuous_ofReal.comp (h00.sub h11)).sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul h01)).mul continuous_const)
    have hmap : Continuous (fun t : ℝ => r • circleVec (2 * Real.pi * t)) := by
      unfold circleVec
      have h1 : Continuous (fun t : ℝ => Real.cos (2 * Real.pi * t) • e2 0) :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul continuous_const
      have h2 : Continuous (fun t : ℝ => Real.sin (2 * Real.pi * t) • e2 1) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul continuous_const
      exact (continuous_const : Continuous fun _ : ℝ => r).smul (h1.add h2)
    exact (hCH.comp hmap).continuousOn
  have heq := windingInt_eq_of_norm_sub_lt
    (hcont_of_cd (contDiff_stereoSupport hK_comp hK_conv h0 hcharts hKpos Ψ))
    (by simp [circleVec, Real.cos_two_pi, Real.sin_two_pi])
    (hcont_of_cd hP_cd)
    (by simp [circleVec, Real.cos_two_pi, Real.sin_two_pi])
    hdom
  omega

/-- Purely analytic global Loewner-4 reduction for strictly convex (`K > 0`) compact `C²` bodies:
if NO positively 1-homogeneous function `H : E3 → ℝ` that is `C²` on `{0}ᶜ` and strictly positive
on `S²` has `complexHessian (fun x => H (stereoLift x))` vanishing only at `0` with winding `-4`
on every circle, then EVERY strictly convex compact `C²` body admits at least two umbilics. -/
theorem caratheodory_of_gaussCurv_pos_of_global_loewner4
    (hLoewner : ∀ H : E3 → ℝ,
      ContDiffOn ℝ 2 H {0}ᶜ →
      (∀ t : ℝ, 0 < t → ∀ v : E3, H (t • v) = t * H v) →
      (∀ v : E3, v ≠ 0 → 0 < H v) →
      (∀ x : E2, x ≠ 0 → complexHessian (fun y => H (stereoLift y)) x ≠ 0) →
      windingInt (fun t => complexHessian (fun y => H (stereoLift y)) (circleVec (2 * Real.pi * t))) ≠ -4)
    {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E3) ∈ interior K)
    (hcharts : ∀ p ∈ frontier K, ∃ Φ h, GraphChart (frontier K) p Φ h)
    (hKpos : ∀ p : frontier K, 0 < gaussCurv hK_comp hK_conv h0 hcharts p) :
    ∃ p ∈ frontier K, ∃ q ∈ frontier K, p ≠ q ∧
      IsUmbilic (frontier K) p ∧ IsUmbilic (frontier K) q := by
  obtain ⟨p₀_val, hp₀_mem, hp₀_umb⟩ := exists_umbilic_of_zero_mem_interior hK_comp hK_conv h0 hcharts
  let p₀ : frontier K := ⟨p₀_val, hp₀_mem⟩
  by_contra hno
  have hsole : ∀ q : frontier K, q ≠ p₀ → ¬ IsUmbilic (frontier K) q.1 := by
    intro q hqp hqumb
    apply hno
    exact ⟨p₀.1, p₀.2, q.1, q.2, fun h => hqp (Subtype.ext h.symm), hp₀_umb, hqumb⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isometry_e3_two_eq (norm_outwardNormal hK_comp hK_conv h0 hcharts p₀)
  obtain ⟨hne, hwind⟩ := windingInt_complexHessian_stereoSupport_sole_umbilic
    hK_comp hK_conv h0 hcharts hKpos hsole hΨ
  let H : E3 → ℝ := fun v => supportFn K (Ψ v)
  have hH_cd : ContDiffOn ℝ 2 H {0}ᶜ := by
    intro v hv
    have hne_v : Ψ v ≠ 0 := fun hz => hv (Ψ.injective (by simpa using hz))
    exact ((contDiffAt_supportFn hK_comp hK_conv h0 hcharts hKpos hne_v).comp v
      Ψ.toContinuousLinearMap.contDiff.contDiffAt).contDiffWithinAt
  have hH_hom : ∀ t : ℝ, 0 < t → ∀ v : E3, H (t • v) = t * H v := by
    intro t ht v
    dsimp only [H]
    rw [map_smul]
    exact supportFn_smul hK_comp ⟨0, interior_subset h0⟩ ht.le (Ψ v)
  have hH_pos : ∀ v : E3, v ≠ 0 → 0 < H v := by
    intro v hv
    dsimp only [H]
    have hne_v : Ψ v ≠ 0 := fun hz => hv (Ψ.injective (by simpa using hz))
    exact supportFn_pos hK_comp h0 hne_v
  have hH_stereo : (fun y : E2 => H (stereoLift y)) = stereoSupport K Ψ := rfl
  have hw1 := hwind 1 one_pos
  simp only [one_smul] at hw1
  exact hLoewner H hH_cd hH_hom hH_pos (by rwa [hH_stereo]) (by rwa [hH_stereo])

end OMA.CaratheodoryAux

theorem OMA.solution : type_of% @OMA.S_wp_caratheodory_conjecture.main := by
  sorry
