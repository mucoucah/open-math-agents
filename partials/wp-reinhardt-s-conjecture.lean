import OMAStatements.S_wp_reinhardt_s_conjecture
-- Problem: Reinhardt's conjecture
-- Upstream: formal-conjectures statements/wp-reinhardt-s-conjecture.lean:0 (declaration OMA.S_wp_reinhardt_s_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- PARTIAL: one open lemma, OMA.ReinhardtAux.core_min (the conjecture in its classical extremal
-- form for POLYGONS: if the regular hexagon (1,0), (1/2, sqrt 3 / 2), ... is a smallest inscribed
-- affinely regular hexagon of a centrally symmetric convex polygon, and every inscribed affinely
-- regular hexagon has 3 det < c area, then the area of the polygon is at least 2 sqrt 3 c,
-- c = smoothedOctagonDensity; no sSup, no Packs, no lattice).
-- Proved here: the reduction of the target to that lemma (gauge admissibility of the hexagon
-- lattice, Blichfeldt bound density <= 1, monotonicity and scaling sandwich, polygon
-- approximation, linear invariance, existence and normalization of a smallest inscribed
-- hexagon), and the unconditional results
--   three_quarters_le_density      : 3/4 <= latticePackingDensity K
--   sqrt_three_div_two_le_density  : sqrt 3 / 2 <= latticePackingDensity K  (Mahler, Fejes Toth)
--   density_ge_of_hexagon, density_ge_of_strip (inscribed and circumscribed hexagon bounds)
--   smoothedOctagonDensity_bounds  : 0.9 < smoothedOctagonDensity < 0.905 (so sqrt 3 / 2 falls short)
--   reinhardt_closedBall, reinhardt_ellipse : the conjectured inequality for discs and ellipses
--   density_image_eq               : linear invariance of the lattice packing density
--   density_ge_three_covol_div_vol : 3 covol / vol K <= density for any inscribed hexagon
--   density_ge_of_two_point        : lattices with two boundary points p, q (p + q, q - p not interior)
--   reinhardt_of_hexagon_body      : the conjectured inequality for centrally symmetric hexagons
--                                    and parallelograms (they tile, density >= 1)
--   hexagon_of_admissible, hexagon_of_packs : Reinhardt-Mahler structure theorem (every packing
--                                    lattice gives an inscribed affinely regular hexagon)
--   density_eq_of_min_hexagon      : density = area / (4 det of a smallest inscribed hexagon)
--   reinhardt_iff_hexagon, reinhardt_iff_area_of_min_regular : the open lemma is equivalent to
--                                    the target, not only sufficient
--   area_ge_three_of_min_regular   : Mahler in extremal form (area >= 3; the open lemma needs 3.126)
--   reinhardt_iff_core             : SORRY-FREE equivalence of the target (all bodies) with
--                                    CoreMinStatement, the statement of the open lemma;
--                                    main_of_core (H : CoreMinStatement) is the reduction.

namespace OMA.ReinhardtAux

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

/-- OPEN: the conjecture in its classical extremal form, for polygons (Reinhardt 1934, Mahler
1947; claimed by Hales and Vajjha, Packings of Smoothed Polygons, arXiv 2405.04331; no Lean
source). Let K be a centrally symmetric convex polygon in which the regular hexagon with
vertices (1, 0), (1/2, sqrt 3 / 2), (-1/2, sqrt 3 / 2) and their negatives is inscribed, and
suppose it is a smallest inscribed affinely regular hexagon: every p1, p2 with p1, p2, p2 - p1
on the boundary of K has determinant at least sqrt 3 / 2. Suppose moreover that no inscribed
affinely regular hexagon is large: 3 det (p1, p2) < c area K for all of them, where c is the
density of the smoothed octagon (otherwise the tiling lattice of a circumscribed hexagon already
gives density c). Then the area of K is at least 2 sqrt 3 c (about 3.126; the disc has area
3.1416, the regular hexagon itself is excluded by the minimality hypothesis). -/
theorem core_min : ∀ F : Set E, F.Finite → (∀ x ∈ F, -x ∈ F) →
    (interior (convexHull ℝ F)).Nonempty →
    (!₂[1, 0] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0] ∈ frontier (convexHull ℝ F) →
    (∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) → Real.sqrt 3 / 2 ≤ covol p₁ p₂) →
    (∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) →
      3 * covol p₁ p₂ < smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal) →
    2 * Real.sqrt 3 * smoothedOctagonDensity ≤ (volume (convexHull ℝ F)).toReal := by
  sorry

/-- The statement of the open lemma core_min, as a proposition. -/
def CoreMinStatement : Prop :=
  ∀ F : Set E, F.Finite → (∀ x ∈ F, -x ∈ F) →
    (interior (convexHull ℝ F)).Nonempty →
    (!₂[1, 0] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0] ∈ frontier (convexHull ℝ F) →
    (∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) → Real.sqrt 3 / 2 ≤ covol p₁ p₂) →
    (∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) →
      3 * covol p₁ p₂ < smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal) →
    2 * Real.sqrt 3 * smoothedOctagonDensity ≤ (volume (convexHull ℝ F)).toReal

/-- The origin is an interior point of a symmetric convex set with nonempty interior. -/
theorem zero_mem_interior (K : Set E) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K) : (0 : E) ∈ interior K := by
  obtain ⟨x, hx⟩ := hint
  have hsub : -interior K ⊆ interior K := by
    apply interior_maximal _ isOpen_interior.neg
    intro y hy
    have := hsym (-y) (interior_subset (Set.mem_neg.mp hy))
    rwa [neg_neg] at this
  have hnx : -x ∈ interior K := hsub (Set.neg_mem_neg.mpr hx)
  have hmid := hc.interior hx hnx (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
  have heq : (2 : ℝ)⁻¹ • x + (2 : ℝ)⁻¹ • (-x) = 0 := by
    rw [smul_neg]; abel
  rwa [heq] at hmid

/-- Triangle inequality in the cone spanned by two points x, y with x - y in K: the gauge of
a x + b y is at least a. -/
theorem gauge_cone_ge (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (x y : E) (hx : 1 ≤ gauge K x) (hxy : gauge K (x - y) ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ≤ gauge K (a • x + b • y) := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero h0
  have h1 : (a + b) • x = (a • x + b • y) + b • (x - y) := by
    rw [smul_sub, add_smul]; abel
  have h2 : gauge K ((a + b) • x) = (a + b) * gauge K x := by
    rw [gauge_smul_of_nonneg (add_nonneg ha hb), smul_eq_mul]
  have h3 : gauge K (b • (x - y)) = b * gauge K (x - y) := by
    rw [gauge_smul_of_nonneg hb, smul_eq_mul]
  have h4 := gauge_add_le hc habs (a • x + b • y) (b • (x - y))
  rw [← h1, h2, h3] at h4
  have h5 := mul_le_mul_of_nonneg_left hx (add_nonneg ha hb)
  have h6 := mul_le_mul_of_nonneg_left hxy hb
  linarith

/-- Admissibility of the hexagon lattice, half plane m >= 0. -/
theorem gauge_lattice_ge_one_aux (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E) (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1)
    (h3 : gauge K (p₂ - p₁) = 1) (m n : ℤ) (hm : 0 ≤ m) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ gauge K ((m : ℝ) • p₁ + (n : ℝ) • p₂) := by
  have h3' : gauge K (p₁ - p₂) = 1 := by
    rw [← neg_sub, gauge_neg hsym, h3]
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases le_or_gt 0 n with hn | hn
  · have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases eq_or_lt_of_le hm with hm0 | hm0
    · have hn1 : 1 ≤ n := by omega
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h := gauge_cone_ge K hc h0 p₂ p₁ h2.ge h3.le (n : ℝ) (m : ℝ) hnR hmR
      rw [add_comm] at h
      linarith
    · have hm1 : 1 ≤ m := by omega
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h := gauge_cone_ge K hc h0 p₁ p₂ h1.ge h3'.le (m : ℝ) (n : ℝ) hmR hnR
      linarith
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = -k := ⟨-n, by ring⟩
    have hk1 : 1 ≤ k := by omega
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rcases le_or_gt k m with hkm | hkm
    · have hkmR : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
        have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        linarith
      have hx : 1 ≤ gauge K (-(p₂ - p₁)) := by rw [gauge_neg hsym, h3]
      have hxy : gauge K (-(p₂ - p₁) - p₁) ≤ 1 := by
        have : -(p₂ - p₁) - p₁ = -p₂ := by abel
        rw [this, gauge_neg hsym, h2]
      have h := gauge_cone_ge K hc h0 (-(p₂ - p₁)) p₁ hx hxy (k : ℝ) ((m : ℝ) - (k : ℝ))
        (by linarith) hkmR
      have heq : (k : ℝ) • (-(p₂ - p₁)) + ((m : ℝ) - (k : ℝ)) • p₁ =
          (m : ℝ) • p₁ + ((-k : ℤ) : ℝ) • p₂ := by
        push_cast
        module
      rw [heq] at h
      linarith
    · have hkmR : (1 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
        have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
        linarith
      have hx : 1 ≤ gauge K (-p₂) := by rw [gauge_neg hsym, h2]
      have hxy : gauge K (-p₂ - -(p₂ - p₁)) ≤ 1 := by
        have : -p₂ - -(p₂ - p₁) = -p₁ := by abel
        rw [this, gauge_neg hsym, h1]
      have h := gauge_cone_ge K hc h0 (-p₂) (-(p₂ - p₁)) hx hxy ((k : ℝ) - (m : ℝ)) (m : ℝ)
        (by linarith) hmR
      have heq : ((k : ℝ) - (m : ℝ)) • (-p₂) + (m : ℝ) • (-(p₂ - p₁)) =
          (m : ℝ) • p₁ + ((-k : ℤ) : ℝ) • p₂ := by
        push_cast
        module
      rw [heq] at h
      linarith

/-- Admissibility of the hexagon lattice: if p1, p2, p2 - p1 have gauge one then every nonzero
point of the lattice they generate has gauge at least one. -/
theorem gauge_lattice_ge_one (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E) (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1)
    (h3 : gauge K (p₂ - p₁) = 1) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ gauge K ((m : ℝ) • p₁ + (n : ℝ) • p₂) := by
  rcases le_or_gt 0 m with hm | hm
  · exact gauge_lattice_ge_one_aux K hc h0 hsym p₁ p₂ h1 h2 h3 m n hm hmn
  · have h := gauge_lattice_ge_one_aux K hc h0 hsym p₁ p₂ h1 h2 h3 (-m) (-n) (by omega)
      (by omega)
    have heq : ((-m : ℤ) : ℝ) • p₁ + ((-n : ℤ) : ℝ) • p₂ =
        -((m : ℝ) • p₁ + (n : ℝ) • p₂) := by
      push_cast
      module
    rwa [heq, gauge_neg hsym] at h

/-- Doubling both generators multiplies the covolume by four. -/
theorem covol_two_smul (p₁ p₂ : E) :
    covol ((2 : ℝ) • p₁) ((2 : ℝ) • p₂) = 4 * covol p₁ p₂ := by
  unfold covol
  have h : ((2 : ℝ) • p₁) 0 * ((2 : ℝ) • p₂) 1 - ((2 : ℝ) • p₁) 1 * ((2 : ℝ) • p₂) 0 =
      4 * (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, abs_mul]
  norm_num

/-- The gauge of a compact neighbourhood of the origin is positive away from the origin. -/
theorem gauge_pos_of_ne (K : Set E) (hK : IsCompact K) (h0 : K ∈ nhds (0 : E)) (x : E)
    (hx : x ≠ 0) : 0 < gauge K x :=
  (gauge_pos (absorbent_nhds_zero h0)
    ((NormedSpace.isVonNBounded_iff ℝ).mpr hK.isBounded)).mpr hx

/-- Every frontier point p1 of a symmetric convex body is a vertex of an inscribed affinely
regular hexagon: there is p2 with p2 and p2 - p1 of gauge one (intermediate value theorem
along a path from p1 to -p1 avoiding the origin). -/
theorem exists_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ : E) (h1 : gauge K p₁ = 1) :
    ∃ p₂ : E, gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 := by
  have hp : p₁ ≠ 0 := by
    rintro rfl
    rw [gauge_zero] at h1
    exact zero_ne_one h1
  set f : E := !₂[-(p₁ 1), p₁ 0] with hf
  have hf0 : f 0 = -(p₁ 1) := by simp [hf]
  have hf1 : f 1 = p₁ 0 := by simp [hf]
  set c : ℝ → E := fun t => (1 - 2 * t) • p₁ + (t * (1 - t)) • f with hcdef
  have hcc : Continuous c := by
    rw [hcdef]
    fun_prop
  have hgc : Continuous (gauge K) := continuous_gauge hc h0
  have hc0 : ∀ t : ℝ, c t ≠ 0 := by
    intro t ht
    have e0 : (c t) 0 = 0 := by rw [ht]; simp
    have e1 : (c t) 1 = 0 := by rw [ht]; simp
    simp only [hcdef, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hf0, hf1] at e0 e1
    have hpos : 0 < (1 - 2 * t) ^ 2 + (t * (1 - t)) ^ 2 := by
      by_contra hneg
      have h1' : (1 - 2 * t) ^ 2 = 0 := by
        nlinarith [sq_nonneg (1 - 2 * t), sq_nonneg (t * (1 - t))]
      have h3 : 1 - 2 * t = 0 := by simpa using h1'
      have h4 : t = 1 / 2 := by linarith
      rw [h4] at hneg
      norm_num at hneg
    have ha : ((1 - 2 * t) ^ 2 + (t * (1 - t)) ^ 2) * p₁ 0 = 0 := by
      linear_combination (1 - 2 * t) * e0 + (t * (1 - t)) * e1
    have hb : ((1 - 2 * t) ^ 2 + (t * (1 - t)) ^ 2) * p₁ 1 = 0 := by
      linear_combination (1 - 2 * t) * e1 - (t * (1 - t)) * e0
    have ha' : p₁ 0 = 0 := (mul_eq_zero.mp ha).resolve_left hpos.ne'
    have hb' : p₁ 1 = 0 := (mul_eq_zero.mp hb).resolve_left hpos.ne'
    apply hp
    ext i
    fin_cases i
    · simpa using ha'
    · simpa using hb'
  set ψ : ℝ → ℝ := fun t => gauge K (c t - gauge K (c t) • p₁) - gauge K (c t) with hψ
  have hψc : Continuous ψ :=
    (hgc.comp (hcc.sub ((hgc.comp hcc).smul continuous_const))).sub (hgc.comp hcc)
  have hc0' : c 0 = p₁ := by simp [hcdef]
  have hc1' : c 1 = -p₁ := by
    simp only [hcdef]
    norm_num
  have hψ0 : ψ 0 = -1 := by
    simp only [hψ, hc0', h1, one_smul, sub_self, gauge_zero]
    norm_num
  have hψ1 : ψ 1 = 1 := by
    have h2 : -p₁ - p₁ = -((2 : ℝ) • p₁) := by
      rw [two_smul]; abel
    simp only [hψ, hc1', gauge_neg hsym, h1, one_smul]
    rw [h2, gauge_neg hsym, gauge_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), h1]
    norm_num
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hψc.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (ψ 0) (ψ 1) := by
    rw [hψ0, hψ1]
    constructor <;> norm_num
  obtain ⟨t, -, ht⟩ := hivt hmem
  have hs : 0 < gauge K (c t) := gauge_pos_of_ne K hK h0 (c t) (hc0 t)
  have ht' : gauge K (c t - gauge K (c t) • p₁) = gauge K (c t) := by
    have h5 : ψ t = gauge K (c t - gauge K (c t) • p₁) - gauge K (c t) := rfl
    linarith
  refine ⟨(gauge K (c t))⁻¹ • c t, ?_, ?_⟩
  · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hs.le), smul_eq_mul, inv_mul_cancel₀ hs.ne']
  · have h6 : (gauge K (c t))⁻¹ • c t - p₁ =
        (gauge K (c t))⁻¹ • (c t - gauge K (c t) • p₁) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [h6, gauge_smul_of_nonneg (inv_nonneg.mpr hs.le), smul_eq_mul, ht',
      inv_mul_cancel₀ hs.ne']

/-- Linear independence from a nonzero determinant. -/
theorem eq_zero_of_combo (u v : E) (h : covol u v ≠ 0) (a b : ℝ) (hab : a • u + b • v = 0) :
    a = 0 ∧ b = 0 := by
  have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h0
    apply h
    unfold covol
    rw [h0, abs_zero]
  have e0 : (a • u + b • v) 0 = 0 := by rw [hab]; simp
  have e1 : (a • u + b • v) 1 = 0 := by rw [hab]; simp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have ha : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * e0 - v 0 * e1
  have hb : b * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * e1 - u 1 * e0
  exact ⟨(mul_eq_zero.mp ha).resolve_right hd, (mul_eq_zero.mp hb).resolve_right hd⟩

/-- An inscribed affinely regular hexagon is nondegenerate. -/
theorem covol_ne_zero_of_hexagon (K : Set E) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    covol p₁ p₂ ≠ 0 := by
  intro hcov
  have hd : p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 = 0 := abs_eq_zero.mp hcov
  have hp : p₁ ≠ 0 := by
    rintro rfl
    rw [gauge_zero] at h1
    exact zero_ne_one h1
  obtain ⟨l, hl⟩ : ∃ l : ℝ, p₂ = l • p₁ := by
    by_cases h : p₁ 0 = 0
    · have h' : p₁ 1 ≠ 0 := by
        intro h''
        apply hp
        ext i
        fin_cases i
        · simpa using h
        · simpa using h''
      refine ⟨p₂ 1 / p₁ 1, ?_⟩
      have h20 : p₂ 0 = 0 := by
        rw [h] at hd
        have : p₁ 1 * p₂ 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h'
      ext i
      fin_cases i
      · simp [h, h20]
      · simp [h']
    · refine ⟨p₂ 0 / p₁ 0, ?_⟩
      have e1 : p₂ 1 = p₂ 0 / p₁ 0 * p₁ 1 := by
        field_simp
        linarith
      ext i
      fin_cases i
      · simp [h]
      · simpa using e1
  have habs : ∀ r : ℝ, gauge K (r • p₁) = |r| := by
    intro r
    rcases le_or_gt 0 r with hr | hr
    · rw [gauge_smul_of_nonneg hr, h1, smul_eq_mul, mul_one, abs_of_nonneg hr]
    · have h4 : r • p₁ = -((-r) • p₁) := by rw [neg_smul, neg_neg]
      rw [h4, gauge_neg hsym, gauge_smul_of_nonneg (by linarith), h1, smul_eq_mul, mul_one,
        abs_of_neg hr]
  have e2 : |l| = 1 := by rw [← habs l, ← hl, h2]
  have e3 : |l - 1| = 1 := by
    have h5 : p₂ - p₁ = (l - 1) • p₁ := by rw [hl, sub_smul, one_smul]
    rw [← habs (l - 1), ← h5, h3]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp e2 with rfl | rfl
  · norm_num at e3
  · norm_num at e3

/-- The lattice generated by 2 p1 and 2 p2, for an inscribed affinely regular hexagon, has no
nonzero point whose half lies in the interior of K. -/
theorem hexagon_admissible (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E) (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1)
    (h3 : gauge K (p₂ - p₁) = 1) :
    ∀ v ∈ lattice ((2 : ℝ) • p₁) ((2 : ℝ) • p₂), v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K := by
  rintro v ⟨m, n, rfl⟩ hv hmem
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hv
  have hge := gauge_lattice_ge_one K hc h0 hsym p₁ p₂ h1 h2 h3 m n hmn
  have hlt := (gauge_lt_one_iff_mem_interior hc h0).mpr hmem
  have heq : (2 : ℝ)⁻¹ • ((m : ℝ) • (2 : ℝ) • p₁ + (n : ℝ) • (2 : ℝ) • p₂) =
      (m : ℝ) • p₁ + (n : ℝ) • p₂ := by
    module
  rw [heq] at hlt
  linarith

/-- The Minkowski admissible-lattice form for a body, from its inscribed-hexagon form: the
lattice generated by 2 p1 and 2 p2 has no nonzero point whose half lies in the interior of K. -/
theorem core (K : Set E) (hc : Convex ℝ K) (hint : (interior K).Nonempty)
    (hsym : ∀ x ∈ K, -x ∈ K)
    (hhex : ∃ p₁ p₂ : E, p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₂ - p₁ ∈ frontier K ∧
      covol p₁ p₂ ≠ 0 ∧ smoothedOctagonDensity ≤ (volume K).toReal / (4 * covol p₁ p₂)) :
    ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧
      (∀ v ∈ lattice b₁ b₂, v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K) ∧
      smoothedOctagonDensity ≤ (volume K).toReal / covol b₁ b₂ := by
  obtain ⟨p₁, p₂, h1, h2, h3, hcov, hd⟩ := hhex
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  refine ⟨(2 : ℝ) • p₁, (2 : ℝ) • p₂, ?_, ?_, ?_⟩
  · rw [covol_two_smul]
    exact mul_ne_zero (by norm_num) hcov
  · exact hexagon_admissible K hc h0 hsym p₁ p₂
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr h1)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr h2)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr h3)
  · rw [covol_two_smul]
    exact hd

/-- For a symmetric convex set, a lattice whose nonzero points have their halves outside the
interior is a packing lattice (Minkowski). -/
theorem packs_of_half_notMem (K : Set E) (hc : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (b₁ b₂ : E)
    (h : ∀ v ∈ lattice b₁ b₂, v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K) : Packs K b₁ b₂ := by
  intro v hv hv0
  rw [Set.disjoint_left]
  intro a ha ha2
  have himg : (fun z => z + v) '' interior K = interior ((fun z => z + v) '' K) :=
    (Homeomorph.addRight v).image_interior K
  rw [← himg] at ha2
  obtain ⟨c, hcK, hca⟩ := ha2
  have hca' : c + v = a := hca
  rw [← hca'] at ha
  have hsub : -interior K ⊆ interior K := by
    apply interior_maximal _ isOpen_interior.neg
    intro x hx
    have := hsym (-x) (interior_subset (Set.mem_neg.mp hx))
    rwa [neg_neg] at this
  have hnc : -c ∈ interior K := hsub (Set.neg_mem_neg.mpr hcK)
  have hmid := hc.interior ha hnc (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ + 2⁻¹ = 1)
  apply h v hv hv0
  have heq : (2 : ℝ)⁻¹ • (c + v) + (2 : ℝ)⁻¹ • (-c) = (2 : ℝ)⁻¹ • v := by
    rw [smul_add, smul_neg]; abel
  rwa [heq] at hmid

/-- The determinant of two plane vectors in the standard basis. -/
theorem det_eq (b₁ b₂ : E) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![b₁, b₂] =
      b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 := by
  have h : ∀ (x : E) (i : Fin 2),
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr x i = x i := fun x i => by simp
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, h]
  ring

/-- A lattice packing of a compact convex set has density at most one (Blichfeldt). -/
theorem density_le_one (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (b₁ b₂ : E) (hcov : covol b₁ b₂ ≠ 0) (hP : Packs K b₁ b₂) :
    (volume K).toReal / covol b₁ b₂ ≤ 1 := by
  have hpos : 0 < covol b₁ b₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  rw [div_le_one hpos]
  by_contra hlt
  rw [not_le] at hlt
  set b₀ : Module.Basis (Fin 2) ℝ E := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hb₀
  have hdet : b₀.det ![b₁, b₂] = b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0 := det_eq b₁ b₂
  have habs : |b₀.det ![b₁, b₂]| = covol b₁ b₂ := by rw [hdet]; rfl
  have hunit : IsUnit (b₀.det ![b₁, b₂]) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, abs_zero] at habs
    exact hcov habs.symm
  obtain ⟨hli, hsp⟩ := b₀.is_basis_iff_det.mpr hunit
  set b : Module.Basis (Fin 2) ℝ E := Module.Basis.mk hli hsp.ge with hb
  have hbv : (⇑b : Fin 2 → E) = ![b₁, b₂] := Module.Basis.coe_mk hli hsp.ge
  have hpar : volume (parallelepiped (⇑b₀)) = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).volume_parallelepiped
  have hF : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (covol b₁ b₂) := by
    rw [ZSpan.measure_fundamentalDomain b volume b₀, hbv, habs,
      measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀ volume), hpar, mul_one]
  have hint : volume (interior K) = volume K :=
    measure_interior_of_null_frontier (hc.addHaar_frontier volume)
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hlt' : volume (ZSpan.fundamentalDomain b) < volume (interior K) := by
    rw [hF, hint]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hpos.le hfin).mpr hlt
  have h_fund := ZSpan.isAddFundamentalDomain' b volume
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨x, y, hxy, hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd h_fund
    isOpen_interior.measurableSet.nullMeasurableSet hlt'
  obtain ⟨_, ⟨a, ha, rfl⟩, c, hcK, hca⟩ := Set.not_disjoint_iff.mp hnd
  have hca' : (y : E) + c = (x : E) + a := hca
  have hw0 : (y : E) - (x : E) ≠ 0 := by
    intro h0
    exact hxy (Subtype.ext (sub_eq_zero.mp h0).symm)
  have hwl : (y : E) - (x : E) ∈ lattice b₁ b₂ := by
    have hmem : (y : E) - (x : E) ∈ (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
      AddSubgroup.sub_mem _ y.2 x.2
    rw [Submodule.mem_toAddSubgroup] at hmem
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
    refine ⟨f 0, f 1, ?_⟩
    rw [← hf, Fin.sum_univ_two, hbv]
    simp [Int.cast_smul_eq_zsmul]
  have ha2 : a ∈ interior ((fun z => z + ((y : E) - (x : E))) '' K) := by
    have himg : (fun z => z + ((y : E) - (x : E))) '' interior K =
        interior ((fun z => z + ((y : E) - (x : E))) '' K) :=
      (Homeomorph.addRight ((y : E) - (x : E))).image_interior K
    rw [← himg]
    refine ⟨c, hcK, ?_⟩
    calc c + ((y : E) - (x : E)) = ((y : E) + c) - (x : E) := by abel
      _ = a := by rw [hca']; abel
  exact Set.disjoint_left.mp (hP _ hwl hw0) ha ha2

/-- The set of lattice packing densities of a compact convex set is bounded above. -/
theorem bddAbove_density (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) :
    BddAbove {δ : ℝ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂} := by
  refine ⟨1, ?_⟩
  rintro δ ⟨b₁, b₂, hcov, hP, rfl⟩
  exact density_le_one K hK hc b₁ b₂ hcov hP

/-- Gauge of a combination with nonnegative coefficients. -/
theorem gauge_combo_le (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E)) (u v : E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gauge K (a • u + b • v) ≤ a * gauge K u + b * gauge K v := by
  have h := gauge_add_le hc (absorbent_nhds_zero h0) (a • u) (b • v)
  rwa [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at h

/-- A parallelogram with vertices 0, u, u + v, v in K lies in K. -/
theorem parallelepiped_subset (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (u v : E) (hu : gauge K u ≤ 1) (hv : gauge K v ≤ 1)
    (huv : gauge K (u + v) ≤ 1) : parallelepiped ![u, v] ⊆ K := by
  intro x hx
  rw [mem_parallelepiped_iff] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht0 : 0 ≤ t 0 := ht.1 0
  have ht1 : 0 ≤ t 1 := ht.1 1
  have ht0' : t 0 ≤ 1 := ht.2 0
  have ht1' : t 1 ≤ 1 := ht.2 1
  rw [← hK.isClosed.closure_eq, ← gauge_le_one_iff_mem_closure hc h0]
  rcases le_total (t 1) (t 0) with h | h
  · have heq : t 0 • u + t 1 • v = (t 0 - t 1) • u + t 1 • (u + v) := by module
    rw [heq]
    have h4 := gauge_combo_le K hc h0 u (u + v) (t 0 - t 1) (t 1) (by linarith) ht1
    have h5 := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ t 0 - t 1)
    have h6 := mul_le_mul_of_nonneg_left huv ht1
    linarith
  · have heq : t 0 • u + t 1 • v = t 0 • (u + v) + (t 1 - t 0) • v := by module
    rw [heq]
    have h4 := gauge_combo_le K hc h0 (u + v) v (t 0) (t 1 - t 0) ht0 (by linarith)
    have h5 := mul_le_mul_of_nonneg_left huv ht0
    have h6 := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ t 1 - t 0)
    linarith

/-- The area of a parallelogram is the covolume of its edge vectors. -/
theorem volume_parallelepiped_eq (u v : E) :
    volume (parallelepiped ![u, v]) = ENNReal.ofReal (covol u v) := by
  have h := MeasureTheory.Measure.addHaar_parallelepiped
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ![u, v]
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, det_eq] at h
  exact h

/-- Two of the three parallelograms of a hexagon meet only along a common edge line. -/
theorem parallelepiped_inter_subset (u v w : E) (huvw : u + v + w = 0) (hcov : covol u v ≠ 0) :
    parallelepiped ![u, v] ∩ parallelepiped ![v, w] ⊆ (Submodule.span ℝ {v} : Set E) := by
  rintro x ⟨hx1, hx2⟩
  rw [mem_parallelepiped_iff] at hx1 hx2
  obtain ⟨s, hs, rfl⟩ := hx1
  obtain ⟨t, ht, hst⟩ := hx2
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hst
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hst ⊢
  have hw : w = -(u + v) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact huvw
  have hcomb : (s 0 + t 1) • u + (s 1 - t 0 + t 1) • v = 0 := by
    have h4 : s 0 • u + s 1 • v - (t 0 • v + t 1 • w) = 0 := sub_eq_zero.mpr hst
    rw [hw] at h4
    rw [← h4]
    module
  obtain ⟨h5, -⟩ := eq_zero_of_combo u v hcov _ _ hcomb
  have hs0 : 0 ≤ s 0 := hs.1 0
  have ht1 : 0 ≤ t 1 := ht.1 1
  have hs0' : s 0 = 0 := by linarith
  rw [hs0', zero_smul, zero_add]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)

/-- A line through the origin is a null set of the plane. -/
theorem volume_span_singleton (v : E) : volume (Submodule.span ℝ {v} : Set E) = 0 := by
  apply MeasureTheory.Measure.addHaar_submodule
  intro h
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton] at h
    exact bot_ne_top h
  · have h1 := finrank_span_singleton (K := ℝ) hv
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    norm_num at h1

/-- A symmetric convex body contains its inscribed affinely regular hexagons, whose area is
three times the covolume of p1, p2 (three parallelograms). -/
theorem three_covol_le_volume (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E) (h1 : gauge K p₁ = 1)
    (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    3 * covol p₁ p₂ ≤ (volume K).toReal := by
  have hcov : covol p₁ p₂ ≠ 0 := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have huvw : p₁ + (p₂ - p₁) + -p₂ = 0 := by abel
  have hvwu : (p₂ - p₁) + -p₂ + p₁ = 0 := by abel
  have hwuv : -p₂ + p₁ + (p₂ - p₁) = 0 := by abel
  have c1 : covol p₁ (p₂ - p₁) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply]
    congr 1
    ring
  have c2 : covol (p₂ - p₁) (-p₂) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    congr 1
    ring
  have c3 : covol (-p₂) p₁ = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.neg_apply]
    congr 1
    ring
  have gw : gauge K (-p₂) ≤ 1 := by rw [gauge_neg hsym]; exact h2.le
  have guv : gauge K (p₁ + (p₂ - p₁)) ≤ 1 := by
    have h4 : p₁ + (p₂ - p₁) = p₂ := by abel
    rw [h4]; exact h2.le
  have gvw : gauge K ((p₂ - p₁) + -p₂) ≤ 1 := by
    have h4 : (p₂ - p₁) + -p₂ = -p₁ := by abel
    rw [h4, gauge_neg hsym]; exact h1.le
  have gwu : gauge K (-p₂ + p₁) ≤ 1 := by
    have h4 : -p₂ + p₁ = -(p₂ - p₁) := by abel
    rw [h4, gauge_neg hsym]; exact h3.le
  have s1 := parallelepiped_subset K hK hc h0 p₁ (p₂ - p₁) h1.le h3.le guv
  have s2 := parallelepiped_subset K hK hc h0 (p₂ - p₁) (-p₂) h3.le gw gvw
  have s3 := parallelepiped_subset K hK hc h0 (-p₂) p₁ gw h1.le gwu
  have mA : volume (parallelepiped ![p₁, p₂ - p₁]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c1]
  have mB : volume (parallelepiped ![p₂ - p₁, -p₂]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c2]
  have mC : volume (parallelepiped ![-p₂, p₁]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c3]
  have nB : NullMeasurableSet (parallelepiped ![p₂ - p₁, -p₂]) volume :=
    (convex_parallelepiped _).nullMeasurableSet volume
  have nC : NullMeasurableSet (parallelepiped ![-p₂, p₁]) volume :=
    (convex_parallelepiped _).nullMeasurableSet volume
  have dAB : volume (parallelepiped ![p₁, p₂ - p₁] ∩ parallelepiped ![p₂ - p₁, -p₂]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ huvw (by rw [c1]; exact hcov))
      (volume_span_singleton _)
  have dBC : volume (parallelepiped ![p₂ - p₁, -p₂] ∩ parallelepiped ![-p₂, p₁]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ hvwu (by rw [c2]; exact hcov))
      (volume_span_singleton _)
  have dCA : volume (parallelepiped ![-p₂, p₁] ∩ parallelepiped ![p₁, p₂ - p₁]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ hwuv (by rw [c3]; exact hcov))
      (volume_span_singleton _)
  have hAB : volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) =
      volume (parallelepiped ![p₁, p₂ - p₁]) + volume (parallelepiped ![p₂ - p₁, -p₂]) :=
    measure_union₀ nB dAB
  have hABC : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) ∪
      parallelepiped ![-p₂, p₁]) =
      volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) +
        volume (parallelepiped ![-p₂, p₁]) := by
    apply measure_union₀ nC
    change volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) ∩
      parallelepiped ![-p₂, p₁]) = 0
    rw [Set.union_inter_distrib_right]
    apply measure_union_null
    · rw [Set.inter_comm]
      exact dCA
    · exact dBC
  have hle : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) ∪
      parallelepiped ![-p₂, p₁]) ≤ volume K :=
    measure_mono (Set.union_subset (Set.union_subset s1 s2) s3)
  rw [hABC, hAB, mA, mB, mC] at hle
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hpos : 0 ≤ covol p₁ p₂ := abs_nonneg _
  have h3c : ENNReal.ofReal (3 * covol p₁ p₂) ≤ volume K := by
    have h4 : ENNReal.ofReal (3 * covol p₁ p₂) = ENNReal.ofReal (covol p₁ p₂) +
        ENNReal.ofReal (covol p₁ p₂) + ENNReal.ofReal (covol p₁ p₂) := by
      rw [← ENNReal.ofReal_add hpos hpos, ← ENNReal.ofReal_add (by linarith) hpos]
      congr 1
      ring
    rw [h4]
    exact hle
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h3c

/-- Unconditional bound: every symmetric convex body has lattice packing density at least 3/4,
attained by the lattice of any inscribed affinely regular hexagon. -/
theorem three_quarters_le_density (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    (3 / 4 : ℝ) ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  obtain ⟨p₁, h1⟩ : ∃ p₁ : E, gauge K p₁ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hg := gauge_pos_of_ne K hK h0 x hx
    refine ⟨(gauge K x)⁻¹ • x, ?_⟩
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']
  obtain ⟨p₂, h2, h3⟩ := exists_hexagon K hK hc h0 hsym p₁ h1
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hcpos : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  have hvol := three_covol_le_volume K hK hc h0 hsym p₁ p₂ h1 h2 h3
  have hP := packs_of_half_notMem K hc hsym _ _
    (hexagon_admissible K hc h0 hsym p₁ p₂ h1 h2 h3)
  have hcov2 : covol ((2 : ℝ) • p₁) ((2 : ℝ) • p₂) ≠ 0 := by
    rw [covol_two_smul]
    exact mul_ne_zero (by norm_num) hcov
  have hle := le_csSup (bddAbove_density K hK hc) ⟨_, _, hcov2, hP, rfl⟩
  refine le_trans ?_ hle
  rw [covol_two_smul, le_div_iff₀ (by positivity)]
  linarith

/-- The cross product (determinant) of two plane vectors. -/
def cr (u x : E) : ℝ := u 0 * x 1 - u 1 * x 0

/-- First coordinate of x in the basis u, v. -/
noncomputable def coA (u v x : E) : ℝ := cr x v / cr u v

/-- Second coordinate of x in the basis u, v. -/
noncomputable def coB (u v x : E) : ℝ := cr u x / cr u v

theorem covol_eq_abs_cr (u v : E) : covol u v = |cr u v| := rfl

theorem cr_ne_zero_of_covol (u v : E) (h : covol u v ≠ 0) : cr u v ≠ 0 := by
  intro h0
  apply h
  rw [covol_eq_abs_cr, h0, abs_zero]

/-- Every plane vector is a combination of two independent vectors. -/
theorem co_expand (u v x : E) (hD : cr u v ≠ 0) : x = coA u v x • u + coB u v x • v := by
  have e0 : x 0 = coA u v x * u 0 + coB u v x * v 0 := by
    change x 0 = cr x v / cr u v * u 0 + cr u x / cr u v * v 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    unfold cr
    ring
  have e1 : x 1 = coA u v x * u 1 + coB u v x * v 1 := by
    change x 1 = cr x v / cr u v * u 1 + cr u x / cr u v * v 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
    unfold cr
    ring
  ext i
  fin_cases i
  · simpa using e0
  · simpa using e1

theorem coA_combo (u v : E) (hD : cr u v ≠ 0) (a b : ℝ) : coA u v (a • u + b • v) = a := by
  have h : cr (a • u + b • v) v = a * cr u v := by
    unfold cr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold coA
  rw [h, mul_div_assoc, div_self hD, mul_one]

theorem coB_combo (u v : E) (hD : cr u v ≠ 0) (a b : ℝ) : coB u v (a • u + b • v) = b := by
  have h : cr u (a • u + b • v) = b * cr u v := by
    unfold cr
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold coB
  rw [h, mul_div_assoc, div_self hD, mul_one]

theorem continuous_coA (u v : E) : Continuous (coA u v) := by
  unfold coA cr
  fun_prop

theorem continuous_coB (u v : E) : Continuous (coB u v) := by
  unfold coB cr
  fun_prop

/-- Star lemma: a point of K strictly beyond the edge p1 p2 of an inscribed hexagon has second
coordinate at most one (otherwise p2 would be an interior point). -/
theorem star_le (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E)) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (a b : ℝ) (hx : a • p₁ + b • p₂ ∈ K) (hab : 1 < a + b) : b ≤ 1 := by
  by_contra hb
  rw [not_le] at hb
  have hgx : gauge K (a • p₁ + b • p₂) ≤ 1 := gauge_le_one_of_mem hx
  rcases le_or_gt 0 a with ha | ha
  · have heq : (a + b) • p₂ = (1 : ℝ) • (a • p₁ + b • p₂) + a • (p₂ - p₁) := by module
    have h4 := gauge_combo_le K hc h0 (a • p₁ + b • p₂) (p₂ - p₁) 1 a zero_le_one ha
    rw [← heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul, h2, h3] at h4
    linarith
  · have heq : b • p₂ = (1 : ℝ) • (a • p₁ + b • p₂) + (-a) • p₁ := by module
    have h4 := gauge_combo_le K hc h0 (a • p₁ + b • p₂) p₁ 1 (-a) zero_le_one (by linarith)
    rw [← heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul, h2, h1] at h4
    linarith

/-- Star lemma for the first coordinate. -/
theorem star_le' (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (a b : ℝ) (hx : a • p₁ + b • p₂ ∈ K) (hab : 1 < a + b) : a ≤ 1 := by
  have h3' : gauge K (p₁ - p₂) = 1 := by rw [← neg_sub, gauge_neg hsym, h3]
  have hx' : b • p₂ + a • p₁ ∈ K := by rwa [add_comm]
  exact star_le K hc h0 p₂ p₁ h2 h1 h3' b a hx' (by linarith)

/-- Covolume of the tiling lattice of a circumscribed centrally symmetric hexagon. -/
theorem covol_strip (e₁ e₂ : E) (A C u : ℝ) :
    covol ((2 * A) • e₁ - u • e₂) ((-u) • e₁ + (2 * C) • e₂) =
      |4 * A * C - u ^ 2| * covol e₁ e₂ := by
  unfold covol
  rw [← abs_mul]
  congr 1
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The tiling lattice of a centrally symmetric hexagon containing K (given by three strips
in the coordinates of a basis e1, e2) has no nonzero point whose half is interior to K. -/
theorem strip_admissible (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (e₁ e₂ : E) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B)
    (hK : ∀ a c : ℝ, a • e₁ + c • e₂ ∈ K → |a| ≤ A ∧ |c| ≤ C ∧ |a + c| ≤ B) :
    ∀ v ∈ lattice ((2 * A) • e₁ - (A + C - B) • e₂) ((-(A + C - B)) • e₁ + (2 * C) • e₂),
      v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K := by
  rintro v ⟨m, n, rfl⟩ hv hmem
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    apply hv
    rw [Int.cast_zero, zero_smul, zero_smul, add_zero]
  have hu0 : 0 ≤ A + C - B := by linarith
  have huA : A + C - B ≤ 2 * A := by linarith
  have huC : A + C - B ≤ 2 * C := by linarith
  have heq : (2 : ℝ)⁻¹ • ((m : ℝ) • ((2 * A) • e₁ - (A + C - B) • e₂) +
      (n : ℝ) • ((-(A + C - B)) • e₁ + (2 * C) • e₂)) =
      (A * m - (A + C - B) / 2 * n) • e₁ + (-((A + C - B) / 2) * m + C * n) • e₂ := by
    module
  rw [heq] at hmem
  have hr : gauge K ((A * m - (A + C - B) / 2 * n) • e₁ +
      (-((A + C - B) / 2) * m + C * n) • e₂) < 1 :=
    (gauge_lt_one_iff_mem_interior hc h0).mpr hmem
  have hr0 : 0 ≤ gauge K ((A * m - (A + C - B) / 2 * n) • e₁ +
      (-((A + C - B) / 2) * m + C * n) • e₂) := gauge_nonneg _
  obtain ⟨t, ht1, htmem⟩ : ∃ t : ℝ, 1 < t ∧ t • ((A * m - (A + C - B) / 2 * n) • e₁ +
      (-((A + C - B) / 2) * m + C * n) • e₂) ∈ K := by
    refine ⟨2 / (1 + gauge K ((A * m - (A + C - B) / 2 * n) • e₁ +
      (-((A + C - B) / 2) * m + C * n) • e₂)), ?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · apply interior_subset
      rw [← gauge_lt_one_iff_mem_interior hc h0, gauge_smul_of_nonneg (by positivity),
        smul_eq_mul, div_mul_eq_mul_div, div_lt_one (by linarith)]
      linarith
  have heq2 : t • ((A * m - (A + C - B) / 2 * n) • e₁ +
      (-((A + C - B) / 2) * m + C * n) • e₂) =
      (t * (A * m - (A + C - B) / 2 * n)) • e₁ +
        (t * (-((A + C - B) / 2) * m + C * n)) • e₂ := by
    module
  rw [heq2] at htmem
  obtain ⟨b1, b2, b3⟩ := hK _ _ htmem
  rw [abs_le] at b1 b2 b3
  have ht0 : 0 < t := by linarith
  have key : A ≤ A * m - (A + C - B) / 2 * n ∨ A * m - (A + C - B) / 2 * n ≤ -A ∨
      C ≤ -((A + C - B) / 2) * m + C * n ∨ -((A + C - B) / 2) * m + C * n ≤ -C ∨
      B ≤ (A * m - (A + C - B) / 2 * n) + (-((A + C - B) / 2) * m + C * n) ∨
      (A * m - (A + C - B) / 2 * n) + (-((A + C - B) / 2) * m + C * n) ≤ -B := by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      rcases le_or_gt 0 n with hn | hn
      · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
        right; left
        nlinarith [mul_nonneg hu0 hn', mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ -1 - m)]
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        right; right; right; right; right
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A - (A + C - B))
          (by linarith : (0 : ℝ) ≤ -1 - m),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * C - (A + C - B))
          (by linarith : (0 : ℝ) ≤ -1 - n)]
    · subst hm
      have hn0 : n ≠ 0 := by
        rcases hmn with h | h
        · exact absurd rfl h
        · exact h
      rcases lt_or_gt_of_ne hn0 with hn | hn
      · have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        right; right; right; left
        push_cast
        nlinarith [mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ -1 - n)]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        right; right; left
        push_cast
        nlinarith [mul_nonneg hC.le (by linarith : (0 : ℝ) ≤ n - 1)]
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      rcases le_or_gt n 0 with hn | hn
      · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        left
        nlinarith [mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ -n),
          mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ m - 1)]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        right; right; right; right; left
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A - (A + C - B))
          (by linarith : (0 : ℝ) ≤ m - 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * C - (A + C - B))
          (by linarith : (0 : ℝ) ≤ n - 1)]
  have h6A := mul_pos (sub_pos.mpr ht1) hA
  have h6B := mul_pos (sub_pos.mpr ht1) hB
  have h6C := mul_pos (sub_pos.mpr ht1) hC
  revert b1 b2 b3 key
  generalize A * (m : ℝ) - (A + C - B) / 2 * n = a
  generalize -((A + C - B) / 2) * (m : ℝ) + C * n = c
  intro b1 b2 b3 key
  rcases key with h | h | h | h | h | h
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b1.2]
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b1.1]
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b2.2]
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b2.1]
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b3.2]
  · have h5 := mul_le_mul_of_nonneg_left h ht0.le
    linarith [b3.1]

/-- Circumscribed hexagon bound: if K lies in the centrally symmetric hexagon cut out by
three strips, the lattice packing density is at least vol K over the area of the hexagon. -/
theorem density_ge_of_strip (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (e₁ e₂ : E) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B)
    (hKs : ∀ a c : ℝ, a • e₁ + c • e₂ ∈ K → |a| ≤ A ∧ |c| ≤ C ∧ |a + c| ≤ B)
    (hcov : covol e₁ e₂ ≠ 0) (hQ : 0 < 4 * A * C - (A + C - B) ^ 2) :
    (volume K).toReal / ((4 * A * C - (A + C - B) ^ 2) * covol e₁ e₂) ≤
      latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hadm := strip_admissible K hc h0 e₁ e₂ A B C hA hB hC h1 h2 h3 hKs
  have hP := packs_of_half_notMem K hc hsym _ _ hadm
  have hcv : covol ((2 * A) • e₁ - (A + C - B) • e₂) ((-(A + C - B)) • e₁ + (2 * C) • e₂) =
      (4 * A * C - (A + C - B) ^ 2) * covol e₁ e₂ := by
    rw [covol_strip, abs_of_pos hQ]
  have hne : covol ((2 * A) • e₁ - (A + C - B) • e₂) ((-(A + C - B)) • e₁ + (2 * C) • e₂) ≠ 0 := by
    rw [hcv]
    exact mul_ne_zero hQ.ne' hcov
  have hle := le_csSup (bddAbove_density K hK hc) ⟨_, _, hne, hP, rfl⟩
  rwa [hcv] at hle

/-- Tip lemma: if x in K has height a + b over the edge u v of an inscribed hexagon, then the
parts of K strictly beyond that edge and beyond the opposite edge have total area at least
(a + b - 1) times the covolume (a parallelogram with vertices u, x, v, u + v - x lies in K and
is cut in two halves by the edge line). -/
theorem tip_pair (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (u v : E) (h1 : gauge K u = 1) (h2 : gauge K v = 1)
    (h3 : gauge K (v - u) = 1) (x : E) (hx : x ∈ K) :
    ENNReal.ofReal ((coA u v x + coB u v x - 1) * covol u v) ≤
      volume (K ∩ {y | 1 < coA u v y + coB u v y}) +
        volume (K ∩ {y | coA u v y + coB u v y < -1}) := by
  have hcov : covol u v ≠ 0 := covol_ne_zero_of_hexagon K hsym u v h1 h2 h3
  have hD : cr u v ≠ 0 := cr_ne_zero_of_covol u v hcov
  have hmemK : ∀ z : E, gauge K z ≤ 1 → z ∈ K := fun z hz => by
    rw [← hK.isClosed.closure_eq]
    exact (gauge_le_one_iff_mem_closure hc h0).mp hz
  have hu : u ∈ K := hmemK u h1.le
  have hv : v ∈ K := hmemK v h2.le
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, x = a • u + b • v := ⟨_, _, co_expand u v x hD⟩
  rw [coA_combo u v hD, coB_combo u v hD]
  rcases le_or_gt (a + b) 1 with hM | hM
  · have hnp : (a + b - 1) * covol u v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
    rw [ENNReal.ofReal_of_nonpos hnp]
    exact bot_le
  have ha1 : a ≤ 1 := star_le' K hc h0 hsym u v h1 h2 h3 a b hx hM
  have hb1 : b ≤ 1 := star_le K hc h0 u v h1 h2 h3 a b hx hM
  have hx' : (1 - a) • u + (1 - b) • v ∈ K := by
    apply hmemK
    have h4 := gauge_combo_le K hc h0 u v (1 - a) (1 - b) (by linarith) (by linarith)
    rw [h1, h2] at h4
    linarith
  have hPK : ∀ y : E,
      -u + y ∈ parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)] → y ∈ K := by
    intro y hy
    rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ht, hyt⟩ := hy
    rw [Fin.sum_univ_two] at hyt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hyt
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : 0 ≤ t 1 := ht.1 1
    have ht0' : t 0 ≤ 1 := ht.2 0
    have ht1' : t 1 ≤ 1 := ht.2 1
    have e1 : (1 - t 0) • u + t 0 • (a • u + b • v) ∈ K :=
      hc hu hx (by linarith) ht0 (by ring)
    have e2 : (1 - t 0) • ((1 - a) • u + (1 - b) • v) + t 0 • v ∈ K :=
      hc hx' hv (by linarith) ht0 (by ring)
    have e3 := hc e1 e2 (by linarith : 0 ≤ 1 - t 1) ht1 (by ring)
    have hyy : y = (1 - t 1) • ((1 - t 0) • u + t 0 • (a • u + b • v)) +
        t 1 • ((1 - t 0) • ((1 - a) • u + (1 - b) • v) + t 0 • v) := by
      have h5 : y = u + (-u + y) := by abel
      rw [h5, hyt]
      module
    rw [hyy]
    exact e3
  have hvolP : volume (parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)]) =
      ENNReal.ofReal ((a + b - 1) * covol u v) := by
    rw [volume_parallelepiped_eq]
    congr 1
    unfold covol
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (a * u 0 + b * v 0 - u 0) * (v 1 - (a * u 1 + b * v 1)) -
        (a * u 1 + b * v 1 - u 1) * (v 0 - (a * u 0 + b * v 0)) =
        (a + b - 1) * (u 0 * v 1 - u 1 * v 0) by ring, abs_mul, abs_of_pos (by linarith)]
  have hsub : (fun y : E => -u + y) ⁻¹'
      parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)] ⊆
      (K ∩ {y | 1 < coA u v y + coB u v y}) ∪
      ((fun y : E => -(u + v) + y) ⁻¹' (K ∩ {y | coA u v y + coB u v y < -1})) ∪
      ((fun y : E => -u + y) ⁻¹' (Submodule.span ℝ {v - u} : Set E)) := by
    intro y hy
    have hyK := hPK y hy
    have hy' := hy
    rw [Set.mem_preimage, mem_parallelepiped_iff] at hy'
    obtain ⟨t, ht, hyt⟩ := hy'
    rw [Fin.sum_univ_two] at hyt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hyt
    have hyc : y = (1 - t 0 + (t 0 - t 1) * a) • u + ((t 0 - t 1) * b + t 1) • v := by
      have h5 : y = u + (-u + y) := by abel
      rw [h5, hyt]
      module
    have hF : coA u v y + coB u v y = 1 + (t 0 - t 1) * (a + b - 1) := by
      rw [hyc, coA_combo u v hD, coB_combo u v hD]
      ring
    rcases lt_trichotomy (t 1) (t 0) with h | h | h
    · left; left
      refine ⟨hyK, ?_⟩
      change 1 < coA u v y + coB u v y
      rw [hF]
      nlinarith
    · right
      change -u + y ∈ (Submodule.span ℝ {v - u} : Set E)
      rw [hyt, h]
      have h7 : t 0 • ((a • u + b • v) - u) + t 0 • (v - (a • u + b • v)) = t 0 • (v - u) := by
        module
      rw [h7]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · left; right
      change -(u + v) + y ∈ K ∩ {y | coA u v y + coB u v y < -1}
      constructor
      · have hw : -u + (u + v - y) ∈
            parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)] := by
          rw [mem_parallelepiped_iff]
          refine ⟨fun i => 1 - t i, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
          · change (0 : ℝ) ≤ 1 - t i
            have h8 : t i ≤ 1 := ht.2 i
            linarith
          · change 1 - t i ≤ 1
            have h8 : 0 ≤ t i := ht.1 i
            linarith
          · rw [Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have h5 : -u + (u + v - y) = (v - u) - (-u + y) := by abel
            rw [h5, hyt]
            module
        have hwK := hPK _ hw
        have h6 : -(u + v) + y = -(u + v - y) := by abel
        rw [h6]
        exact hsym _ hwK
      · change coA u v (-(u + v) + y) + coB u v (-(u + v) + y) < -1
        have hz : -(u + v) + y =
            (-t 0 + (t 0 - t 1) * a) • u + ((t 0 - t 1) * b + t 1 - 1) • v := by
          rw [hyc]
          module
        rw [hz, coA_combo u v hD, coB_combo u v hD]
        nlinarith
  have hnull : volume ((fun y : E => -u + y) ⁻¹' (Submodule.span ℝ {v - u} : Set E)) = 0 := by
    rw [measure_preimage_add]
    exact volume_span_singleton _
  have hm1 : volume ((fun y : E => -u + y) ⁻¹'
      parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)]) =
      ENNReal.ofReal ((a + b - 1) * covol u v) := by
    rw [measure_preimage_add, hvolP]
  have hm2 : volume ((fun y : E => -(u + v) + y) ⁻¹'
      (K ∩ {y | coA u v y + coB u v y < -1})) =
      volume (K ∩ {y | coA u v y + coB u v y < -1}) := measure_preimage_add _ _ _
  calc ENNReal.ofReal ((a + b - 1) * covol u v)
      = volume ((fun y : E => -u + y) ⁻¹'
          parallelepiped ![(a • u + b • v) - u, v - (a • u + b • v)]) := hm1.symm
    _ ≤ volume ((K ∩ {y | 1 < coA u v y + coB u v y}) ∪
          ((fun y : E => -(u + v) + y) ⁻¹' (K ∩ {y | coA u v y + coB u v y < -1})) ∪
          ((fun y : E => -u + y) ⁻¹' (Submodule.span ℝ {v - u} : Set E))) := measure_mono hsub
    _ ≤ volume ((K ∩ {y | 1 < coA u v y + coB u v y}) ∪
          ((fun y : E => -(u + v) + y) ⁻¹' (K ∩ {y | coA u v y + coB u v y < -1}))) +
          volume ((fun y : E => -u + y) ⁻¹' (Submodule.span ℝ {v - u} : Set E)) :=
        measure_union_le _ _
    _ ≤ volume (K ∩ {y | 1 < coA u v y + coB u v y}) +
          volume ((fun y : E => -(u + v) + y) ⁻¹' (K ∩ {y | coA u v y + coB u v y < -1})) +
          volume ((fun y : E => -u + y) ⁻¹' (Submodule.span ℝ {v - u} : Set E)) :=
        add_le_add_left (measure_union_le _ _) _
    _ = volume (K ∩ {y | 1 < coA u v y + coB u v y}) +
          volume (K ∩ {y | coA u v y + coB u v y < -1}) := by
        rw [hm2, hnull, add_zero]

/-- Density bound from the lattice of an inscribed affinely regular hexagon. -/
theorem density_ge_of_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    (volume K).toReal / (4 * covol p₁ p₂) ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hP := packs_of_half_notMem K hc hsym _ _
    (hexagon_admissible K hc h0 hsym p₁ p₂ h1 h2 h3)
  have hcov2 : covol ((2 : ℝ) • p₁) ((2 : ℝ) • p₂) ≠ 0 := by
    rw [covol_two_smul]
    exact mul_ne_zero (by norm_num) hcov
  have hle := le_csSup (bddAbove_density K hK hc) ⟨_, _, hcov2, hP, rfl⟩
  rwa [covol_two_smul] at hle

/-- Height over the second edge in the coordinates of the first. -/
theorem co_rot2 (p₁ p₂ : E) (hD : cr p₁ p₂ ≠ 0) (y : E) :
    coA p₂ (p₂ - p₁) y + coB p₂ (p₂ - p₁) y = coB p₁ p₂ y := by
  have hD2 : cr p₂ (p₂ - p₁) ≠ 0 := by
    have h : cr p₂ (p₂ - p₁) = cr p₁ p₂ := by
      unfold cr
      simp only [PiLp.sub_apply]
      ring
    rw [h]
    exact hD
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = a • p₁ + b • p₂ := ⟨_, _, co_expand p₁ p₂ y hD⟩
  rw [coB_combo p₁ p₂ hD]
  have heq : a • p₁ + b • p₂ = (a + b) • p₂ + (-a) • (p₂ - p₁) := by module
  rw [heq, coA_combo _ _ hD2, coB_combo _ _ hD2]
  ring

/-- Height over the third edge in the coordinates of the first. -/
theorem co_rot3 (p₁ p₂ : E) (hD : cr p₁ p₂ ≠ 0) (y : E) :
    coA (p₂ - p₁) (-p₁) y + coB (p₂ - p₁) (-p₁) y = -coA p₁ p₂ y := by
  have hD3 : cr (p₂ - p₁) (-p₁) ≠ 0 := by
    have h : cr (p₂ - p₁) (-p₁) = cr p₁ p₂ := by
      unfold cr
      simp only [PiLp.sub_apply, PiLp.neg_apply]
      ring
    rw [h]
    exact hD
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = a • p₁ + b • p₂ := ⟨_, _, co_expand p₁ p₂ y hD⟩
  rw [coA_combo p₁ p₂ hD]
  have heq : a • p₁ + b • p₂ = b • (p₂ - p₁) + (-a - b) • (-p₁) := by module
  rw [heq, coA_combo _ _ hD3, coB_combo _ _ hD3]
  ring

/-- A point of K lies beyond at most one pair of opposite edges of an inscribed hexagon. -/
theorem excl (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (a b : ℝ) (hy : a • p₁ + b • p₂ ∈ K) :
    (1 < |a + b| → |a| ≤ 1 ∧ |b| ≤ 1) ∧ (1 < |b| → |a| ≤ 1) := by
  have hq2 : gauge K ((p₂ - p₁) - p₂) = 1 := by
    have h : (p₂ - p₁) - p₂ = -p₁ := by abel
    rw [h, gauge_neg hsym, h1]
  have hny : (-a) • p₁ + (-b) • p₂ ∈ K := by
    have h : (-a) • p₁ + (-b) • p₂ = -(a • p₁ + b • p₂) := by module
    rw [h]
    exact hsym _ hy
  constructor
  · intro h
    rcases lt_abs.mp h with h' | h'
    · have ha := star_le' K hc h0 hsym p₁ p₂ h1 h2 h3 a b hy h'
      have hb := star_le K hc h0 p₁ p₂ h1 h2 h3 a b hy h'
      exact ⟨abs_le.mpr ⟨by linarith, ha⟩, abs_le.mpr ⟨by linarith, hb⟩⟩
    · have ha := star_le' K hc h0 hsym p₁ p₂ h1 h2 h3 (-a) (-b) hny (by linarith)
      have hb := star_le K hc h0 p₁ p₂ h1 h2 h3 (-a) (-b) hny (by linarith)
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro h
    rcases lt_abs.mp h with h' | h'
    · have hy2 : (a + b) • p₂ + (-a) • (p₂ - p₁) ∈ K := by
        have h4 : (a + b) • p₂ + (-a) • (p₂ - p₁) = a • p₁ + b • p₂ := by module
        rw [h4]
        exact hy
      have hA := star_le' K hc h0 hsym p₂ (p₂ - p₁) h2 h3 hq2 (a + b) (-a) hy2 (by linarith)
      have hB := star_le K hc h0 p₂ (p₂ - p₁) h2 h3 hq2 (a + b) (-a) hy2 (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hy2 : (-a + -b) • p₂ + a • (p₂ - p₁) ∈ K := by
        have h4 : (-a + -b) • p₂ + a • (p₂ - p₁) = (-a) • p₁ + (-b) • p₂ := by module
        rw [h4]
        exact hny
      have hA := star_le' K hc h0 hsym p₂ (p₂ - p₁) h2 h3 hq2 (-a + -b) a hy2 (by linarith)
      have hB := star_le K hc h0 p₂ (p₂ - p₁) h2 h3 hq2 (-a + -b) a hy2 (by linarith)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The three parallelograms of the hexagon lie between all three pairs of edge lines. -/
theorem hexpart_coords (p₁ p₂ : E) (hD : cr p₁ p₂ ≠ 0) (y : E)
    (hy : y ∈ parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪
      parallelepiped ![-p₂, p₁]) :
    |coA p₁ p₂ y + coB p₁ p₂ y| ≤ 1 ∧ |coB p₁ p₂ y| ≤ 1 ∧ |coA p₁ p₂ y| ≤ 1 := by
  rcases hy with (hy | hy) | hy
  · rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : 0 ≤ t 1 := ht.1 1
    have ht0' : t 0 ≤ 1 := ht.2 0
    have ht1' : t 1 ≤ 1 := ht.2 1
    have heq : t 0 • p₁ + t 1 • (p₂ - p₁) = (t 0 - t 1) • p₁ + t 1 • p₂ := by module
    rw [heq, coA_combo _ _ hD, coB_combo _ _ hD]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : 0 ≤ t 1 := ht.1 1
    have ht0' : t 0 ≤ 1 := ht.2 0
    have ht1' : t 1 ≤ 1 := ht.2 1
    have heq : t 0 • (p₂ - p₁) + t 1 • (-p₂) = (-t 0) • p₁ + (t 0 - t 1) • p₂ := by module
    rw [heq, coA_combo _ _ hD, coB_combo _ _ hD]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht0 : 0 ≤ t 0 := ht.1 0
    have ht1 : 0 ≤ t 1 := ht.1 1
    have ht0' : t 0 ≤ 1 := ht.2 0
    have ht1' : t 1 ≤ 1 := ht.2 1
    have heq : t 0 • (-p₂) + t 1 • p₁ = t 1 • p₁ + (-t 0) • p₂ := by module
    rw [heq, coA_combo _ _ hD, coB_combo _ _ hD]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The three parallelograms of a hexagon have total area three times the covolume. -/
theorem volume_three_parallelepipeds (p₁ p₂ : E) (hcov : covol p₁ p₂ ≠ 0) :
    volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪
      parallelepiped ![-p₂, p₁]) = ENNReal.ofReal (3 * covol p₁ p₂) := by
  have huvw : p₁ + (p₂ - p₁) + -p₂ = 0 := by abel
  have hvwu : (p₂ - p₁) + -p₂ + p₁ = 0 := by abel
  have hwuv : -p₂ + p₁ + (p₂ - p₁) = 0 := by abel
  have c1 : covol p₁ (p₂ - p₁) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply]
    congr 1
    ring
  have c2 : covol (p₂ - p₁) (-p₂) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    congr 1
    ring
  have c3 : covol (-p₂) p₁ = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.neg_apply]
    congr 1
    ring
  have mA : volume (parallelepiped ![p₁, p₂ - p₁]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c1]
  have mB : volume (parallelepiped ![p₂ - p₁, -p₂]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c2]
  have mC : volume (parallelepiped ![-p₂, p₁]) = ENNReal.ofReal (covol p₁ p₂) := by
    rw [volume_parallelepiped_eq, c3]
  have nB : NullMeasurableSet (parallelepiped ![p₂ - p₁, -p₂]) volume :=
    (convex_parallelepiped _).nullMeasurableSet volume
  have nC : NullMeasurableSet (parallelepiped ![-p₂, p₁]) volume :=
    (convex_parallelepiped _).nullMeasurableSet volume
  have dAB : volume (parallelepiped ![p₁, p₂ - p₁] ∩ parallelepiped ![p₂ - p₁, -p₂]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ huvw (by rw [c1]; exact hcov))
      (volume_span_singleton _)
  have dBC : volume (parallelepiped ![p₂ - p₁, -p₂] ∩ parallelepiped ![-p₂, p₁]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ hvwu (by rw [c2]; exact hcov))
      (volume_span_singleton _)
  have dCA : volume (parallelepiped ![-p₂, p₁] ∩ parallelepiped ![p₁, p₂ - p₁]) = 0 :=
    measure_mono_null (parallelepiped_inter_subset _ _ _ hwuv (by rw [c3]; exact hcov))
      (volume_span_singleton _)
  have hAB : volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) =
      volume (parallelepiped ![p₁, p₂ - p₁]) + volume (parallelepiped ![p₂ - p₁, -p₂]) :=
    measure_union₀ nB dAB
  have hABC : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) ∪
      parallelepiped ![-p₂, p₁]) =
      volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) +
        volume (parallelepiped ![-p₂, p₁]) := by
    apply measure_union₀ nC
    change volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂]) ∩
      parallelepiped ![-p₂, p₁]) = 0
    rw [Set.union_inter_distrib_right]
    apply measure_union_null
    · rw [Set.inter_comm]
      exact dCA
    · exact dBC
  have hpos : 0 ≤ covol p₁ p₂ := abs_nonneg _
  rw [hABC, hAB, mA, mB, mC, ← ENNReal.ofReal_add hpos hpos,
    ← ENNReal.ofReal_add (by linarith) hpos]
  congr 1
  ring

/-- Splitting the part of K outside a strip into its two sides. -/
theorem volume_abs_region (K : Set E) (hKm : MeasurableSet K) (f : E → ℝ) (hf : Measurable f) :
    volume (K ∩ {y | 1 < |f y|}) =
      volume (K ∩ {y | 1 < f y}) + volume (K ∩ {y | f y < -1}) := by
  have hset : K ∩ {y | 1 < |f y|} = (K ∩ {y | 1 < f y}) ∪ (K ∩ {y | f y < -1}) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, lt_abs]
    constructor
    · rintro ⟨hy, h | h⟩
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, by linarith⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact ⟨hy, Or.inl h⟩
      · exact ⟨hy, Or.inr (by linarith)⟩
  rw [hset]
  apply measure_union
  · rw [Set.disjoint_left]
    rintro y ⟨-, h⟩ ⟨-, h'⟩
    simp only [Set.mem_ofPred_eq] at h h'
    linarith
  · exact hKm.inter (measurableSet_lt hf measurable_const)

/-- Area bound: K contains the inscribed hexagon (three parallelograms) and, beyond each pair
of opposite edges, a region of area at least (height - 1) times the covolume. -/
theorem area_bound (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E) (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1)
    (h3 : gauge K (p₂ - p₁) = 1) (x₁ x₂ x₃ : E) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) :
    ENNReal.ofReal (3 * covol p₁ p₂) +
      ENNReal.ofReal ((coA p₁ p₂ x₁ + coB p₁ p₂ x₁ - 1) * covol p₁ p₂) +
      ENNReal.ofReal ((coB p₁ p₂ x₂ - 1) * covol p₁ p₂) +
      ENNReal.ofReal ((-coA p₁ p₂ x₃ - 1) * covol p₁ p₂) ≤ volume K := by
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hD := cr_ne_zero_of_covol p₁ p₂ hcov
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have mA : Measurable (coA p₁ p₂) := (continuous_coA p₁ p₂).measurable
  have mB : Measurable (coB p₁ p₂) := (continuous_coB p₁ p₂).measurable
  have hq2 : gauge K ((p₂ - p₁) - p₂) = 1 := by
    have h : (p₂ - p₁) - p₂ = -p₁ := by abel
    rw [h, gauge_neg hsym, h1]
  have hq3a : gauge K (-p₁) = 1 := by rw [gauge_neg hsym, h1]
  have hq3 : gauge K (-p₁ - (p₂ - p₁)) = 1 := by
    have h : -p₁ - (p₂ - p₁) = -p₂ := by abel
    rw [h, gauge_neg hsym, h2]
  have c2 : covol p₂ (p₂ - p₁) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply]
    congr 1
    ring
  have c3 : covol (p₂ - p₁) (-p₁) = covol p₁ p₂ := by
    unfold covol
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    congr 1
    ring
  have t1 := tip_pair K hK hc h0 hsym p₁ p₂ h1 h2 h3 x₁ hx₁
  have t2 := tip_pair K hK hc h0 hsym p₂ (p₂ - p₁) h2 h3 hq2 x₂ hx₂
  have t3 := tip_pair K hK hc h0 hsym (p₂ - p₁) (-p₁) h3 hq3a hq3 x₃ hx₃
  simp only [co_rot2 p₁ p₂ hD, c2] at t2
  simp only [co_rot3 p₁ p₂ hD, c3] at t3
  have r1 : volume (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) =
      volume (K ∩ {y | 1 < coA p₁ p₂ y + coB p₁ p₂ y}) +
        volume (K ∩ {y | coA p₁ p₂ y + coB p₁ p₂ y < -1}) :=
    volume_abs_region K hKm (fun y => coA p₁ p₂ y + coB p₁ p₂ y) (mA.add mB)
  have r2 : volume (K ∩ {y | 1 < |coB p₁ p₂ y|}) =
      volume (K ∩ {y | 1 < coB p₁ p₂ y}) + volume (K ∩ {y | coB p₁ p₂ y < -1}) :=
    volume_abs_region K hKm (coB p₁ p₂) mB
  have r3 : volume (K ∩ {y | 1 < |-coA p₁ p₂ y|}) =
      volume (K ∩ {y | 1 < -coA p₁ p₂ y}) + volume (K ∩ {y | -coA p₁ p₂ y < -1}) :=
    volume_abs_region K hKm (fun y => -coA p₁ p₂ y) mA.neg
  rw [← r1] at t1
  rw [← r2] at t2
  rw [← r3] at t3
  have gw : gauge K (-p₂) ≤ 1 := by rw [gauge_neg hsym]; exact h2.le
  have guv : gauge K (p₁ + (p₂ - p₁)) ≤ 1 := by
    have h4 : p₁ + (p₂ - p₁) = p₂ := by abel
    rw [h4]; exact h2.le
  have gvw : gauge K ((p₂ - p₁) + -p₂) ≤ 1 := by
    have h4 : (p₂ - p₁) + -p₂ = -p₁ := by abel
    rw [h4, gauge_neg hsym]; exact h1.le
  have gwu : gauge K (-p₂ + p₁) ≤ 1 := by
    have h4 : -p₂ + p₁ = -(p₂ - p₁) := by abel
    rw [h4, gauge_neg hsym]; exact h3.le
  have s1 := parallelepiped_subset K hK hc h0 p₁ (p₂ - p₁) h1.le h3.le guv
  have s2 := parallelepiped_subset K hK hc h0 (p₂ - p₁) (-p₂) h3.le gw gvw
  have s3 := parallelepiped_subset K hK hc h0 (-p₂) p₁ gw h1.le gwu
  have hH : (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ⊆ K := Set.union_subset (Set.union_subset s1 s2) s3
  have vH : volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) = ENNReal.ofReal (3 * covol p₁ p₂) :=
    volume_three_parallelepipeds p₁ p₂ hcov
  have ma : MeasurableSet (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) :=
    hKm.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp (mA.add mB)))
  have mb : MeasurableSet (K ∩ {y | 1 < |coB p₁ p₂ y|}) :=
    hKm.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp mB))
  have mc : MeasurableSet (K ∩ {y | 1 < |-coA p₁ p₂ y|}) :=
    hKm.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp mA.neg))
  have hex : ∀ y ∈ K, (1 < |coA p₁ p₂ y + coB p₁ p₂ y| →
      |coA p₁ p₂ y| ≤ 1 ∧ |coB p₁ p₂ y| ≤ 1) ∧ (1 < |coB p₁ p₂ y| → |coA p₁ p₂ y| ≤ 1) := by
    intro y hy
    have hy' : coA p₁ p₂ y • p₁ + coB p₁ p₂ y • p₂ ∈ K := by
      rw [← co_expand p₁ p₂ y hD]
      exact hy
    exact excl K hc h0 hsym p₁ p₂ h1 h2 h3 _ _ hy'
  have d01 : Disjoint (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨-, hy2⟩
    exact absurd hy2 (not_lt.mpr (hexpart_coords p₁ p₂ hD y hy).1)
  have d02 : Disjoint (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) (K ∩ {y | 1 < |coB p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨-, hy2⟩
    exact absurd hy2 (not_lt.mpr (hexpart_coords p₁ p₂ hD y hy).2.1)
  have d03 : Disjoint (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) (K ∩ {y | 1 < |-coA p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨-, hy2⟩
    have h5 : 1 < |-coA p₁ p₂ y| := hy2
    rw [abs_neg] at h5
    exact absurd h5 (not_lt.mpr (hexpart_coords p₁ p₂ hD y hy).2.2)
  have d12 : Disjoint (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) (K ∩ {y | 1 < |coB p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y ⟨hyK, hy1⟩ ⟨-, hy2⟩
    exact absurd hy2 (not_lt.mpr ((hex y hyK).1 hy1).2)
  have d13 : Disjoint (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) (K ∩ {y | 1 < |-coA p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y ⟨hyK, hy1⟩ ⟨-, hy2⟩
    have h5 : 1 < |-coA p₁ p₂ y| := hy2
    rw [abs_neg] at h5
    exact absurd h5 (not_lt.mpr ((hex y hyK).1 hy1).1)
  have d23 : Disjoint (K ∩ {y | 1 < |coB p₁ p₂ y|}) (K ∩ {y | 1 < |-coA p₁ p₂ y|}) := by
    rw [Set.disjoint_left]
    rintro y ⟨hyK, hy1⟩ ⟨-, hy2⟩
    have h5 : 1 < |-coA p₁ p₂ y| := hy2
    rw [abs_neg] at h5
    exact absurd h5 (not_lt.mpr ((hex y hyK).2 hy1))
  have e1 : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|})) = volume (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) + volume (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) := measure_union d01 ma
  have e2 : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |coB p₁ p₂ y|})) = volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|})) + volume (K ∩ {y | 1 < |coB p₁ p₂ y|}) :=
    measure_union (Set.disjoint_union_left.mpr ⟨d02, d12⟩) mb
  have e3 : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |-coA p₁ p₂ y|})) =
      volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |coB p₁ p₂ y|})) + volume (K ∩ {y | 1 < |-coA p₁ p₂ y|}) :=
    measure_union (Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩) mc
  have hsub : (parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |-coA p₁ p₂ y|}) ⊆ K :=
    Set.union_subset (Set.union_subset (Set.union_subset hH Set.inter_subset_left)
      Set.inter_subset_left) Set.inter_subset_left
  have hle : volume ((parallelepiped ![p₁, p₂ - p₁] ∪ parallelepiped ![p₂ - p₁, -p₂] ∪ parallelepiped ![-p₂, p₁]) ∪ (K ∩ {y | 1 < |coA p₁ p₂ y + coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |coB p₁ p₂ y|}) ∪ (K ∩ {y | 1 < |-coA p₁ p₂ y|})) ≤ volume K := measure_mono hsub
  rw [e3, e2, e1, vH] at hle
  exact le_trans (add_le_add (add_le_add (add_le_add le_rfl t1) t2) t3) hle

/-- The area factor of a circumscribed hexagon is positive. -/
theorem strip_area_pos (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B) :
    0 < 4 * A * C - (A + C - B) ^ 2 := by
  have hu0 : 0 ≤ A + C - B := by linarith
  rcases hu0.eq_or_lt with hu | hu
  · rw [← hu]
    nlinarith
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A - (A + C - B))
      (by linarith : (0 : ℝ) ≤ 2 * C - (A + C - B)), mul_pos hu hB]

/-- Circumscribed-hexagon half of the two-lattice argument: for every inscribed affinely
regular hexagon, the lattice packing density is at least 3 covol / vol K (the tiling lattice
of the circumscribed hexagon with the same edge directions). -/
theorem density_ge_three_covol_div_vol (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    3 * covol p₁ p₂ / (volume K).toReal ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hD := cr_ne_zero_of_covol p₁ p₂ hcov
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  have hne : K.Nonempty := ⟨0, mem_of_mem_nhds h0⟩
  have hmemK : ∀ z : E, gauge K z ≤ 1 → z ∈ K := fun z hz => by
    rw [← hK.isClosed.closure_eq]
    exact (gauge_le_one_iff_mem_closure hc h0).mp hz
  have hp₁K : p₁ ∈ K := hmemK p₁ h1.le
  have hp₂K : p₂ ∈ K := hmemK p₂ h2.le
  obtain ⟨x₁, hx₁, hmax₁⟩ := hK.exists_isMaxOn hne
    ((continuous_coA p₁ p₂).add (continuous_coB p₁ p₂)).continuousOn
  obtain ⟨x₂, hx₂, hmax₂⟩ := hK.exists_isMaxOn hne (continuous_coB p₁ p₂).continuousOn
  obtain ⟨x₃, hx₃, hmax₃⟩ := hK.exists_isMaxOn hne (continuous_coA p₁ p₂).neg.continuousOn
  have hm₁ : ∀ y ∈ K, coA p₁ p₂ y + coB p₁ p₂ y ≤ coA p₁ p₂ x₁ + coB p₁ p₂ x₁ :=
    fun y hy => isMaxOn_iff.mp hmax₁ y hy
  have hm₂ : ∀ y ∈ K, coB p₁ p₂ y ≤ coB p₁ p₂ x₂ := fun y hy => isMaxOn_iff.mp hmax₂ y hy
  have hm₃ : ∀ y ∈ K, -coA p₁ p₂ y ≤ -coA p₁ p₂ x₃ := fun y hy => isMaxOn_iff.mp hmax₃ y hy
  have harea := area_bound K hK hc h0 hsym p₁ p₂ h1 h2 h3 x₁ x₂ x₃ hx₁ hx₂ hx₃
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ, coA p₁ p₂ x₁ + coB p₁ p₂ x₁ = M := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ, coB p₁ p₂ x₂ = M := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M : ℝ, -coA p₁ p₂ x₃ = M := ⟨_, rfl⟩
  rw [hM₁] at hm₁ harea
  rw [hM₂] at hm₂ harea
  rw [hM₃] at hm₃ harea
  have hpar : ∀ a c : ℝ, a • p₁ + c • p₂ ∈ K → |a| ≤ M₃ ∧ |c| ≤ M₂ ∧ |a + c| ≤ M₁ := by
    intro a c hy
    have hny : (-a) • p₁ + (-c) • p₂ ∈ K := by
      have h : (-a) • p₁ + (-c) • p₂ = -(a • p₁ + c • p₂) := by module
      rw [h]
      exact hsym _ hy
    have e1 := hm₁ _ hy
    have e1' := hm₁ _ hny
    have e2 := hm₂ _ hy
    have e2' := hm₂ _ hny
    have e3 := hm₃ _ hy
    have e3' := hm₃ _ hny
    rw [coA_combo p₁ p₂ hD, coB_combo p₁ p₂ hD] at e1 e1'
    rw [coB_combo p₁ p₂ hD] at e2 e2'
    rw [coA_combo p₁ p₂ hD] at e3 e3'
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have h10 : (1 : ℝ) • p₁ + (0 : ℝ) • p₂ ∈ K := by
    rw [one_smul, zero_smul, add_zero]
    exact hp₁K
  have h01 : (0 : ℝ) • p₁ + (1 : ℝ) • p₂ ∈ K := by
    rw [one_smul, zero_smul, zero_add]
    exact hp₂K
  obtain ⟨g3, -, g1⟩ := hpar 1 0 h10
  obtain ⟨-, g2, -⟩ := hpar 0 1 h01
  rw [abs_one] at g3 g2
  rw [add_zero, abs_one] at g1
  have hx₁' : coA p₁ p₂ x₁ • p₁ + coB p₁ p₂ x₁ • p₂ ∈ K := by
    rw [← co_expand p₁ p₂ x₁ hD]
    exact hx₁
  have hx₂' : coA p₁ p₂ x₂ • p₁ + coB p₁ p₂ x₂ • p₂ ∈ K := by
    rw [← co_expand p₁ p₂ x₂ hD]
    exact hx₂
  have hx₃' : coA p₁ p₂ x₃ • p₁ + coB p₁ p₂ x₃ • p₂ ∈ K := by
    rw [← co_expand p₁ p₂ x₃ hD]
    exact hx₃
  have tri1 : M₁ ≤ M₃ + M₂ := by
    obtain ⟨q3, q2, -⟩ := hpar _ _ hx₁'
    have := le_abs_self (coA p₁ p₂ x₁)
    have := le_abs_self (coB p₁ p₂ x₁)
    linarith
  have tri2 : M₂ ≤ M₁ + M₃ := by
    obtain ⟨q3, -, q1⟩ := hpar _ _ hx₂'
    have := le_abs_self (coA p₁ p₂ x₂ + coB p₁ p₂ x₂)
    have := neg_abs_le (coA p₁ p₂ x₂)
    linarith
  have tri3 : M₃ ≤ M₁ + M₂ := by
    obtain ⟨-, q2, q1⟩ := hpar _ _ hx₃'
    have := neg_abs_le (coA p₁ p₂ x₃ + coB p₁ p₂ x₃)
    have := le_abs_self (coB p₁ p₂ x₃)
    linarith
  -- the area bound in real numbers
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hX : (M₁ + M₂ + M₃) * covol p₁ p₂ ≤ (volume K).toReal := by
    have e : ENNReal.ofReal ((M₁ + M₂ + M₃) * covol p₁ p₂) =
        ENNReal.ofReal (3 * covol p₁ p₂) + ENNReal.ofReal ((M₁ - 1) * covol p₁ p₂) +
          ENNReal.ofReal ((M₂ - 1) * covol p₁ p₂) + ENNReal.ofReal ((M₃ - 1) * covol p₁ p₂) := by
      have a0 : 0 ≤ 3 * covol p₁ p₂ := by positivity
      have a1 : 0 ≤ (M₁ - 1) * covol p₁ p₂ := mul_nonneg (by linarith) hd.le
      have a2 : 0 ≤ (M₂ - 1) * covol p₁ p₂ := mul_nonneg (by linarith) hd.le
      have a3 : 0 ≤ (M₃ - 1) * covol p₁ p₂ := mul_nonneg (by linarith) hd.le
      rw [← ENNReal.ofReal_add a0 a1, ← ENNReal.ofReal_add (by linarith) a2,
        ← ENNReal.ofReal_add (by linarith) a3]
      congr 1
      ring
    rw [← e] at harea
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp harea
  have hσ : 0 < M₁ + M₂ + M₃ := by linarith
  have hQ : 0 < 4 * M₃ * M₂ - (M₃ + M₂ - M₁) ^ 2 :=
    strip_area_pos M₃ M₁ M₂ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hB := density_ge_of_strip K hK hc hint hsym p₁ p₂ M₃ M₁ M₂ (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) hpar hcov hQ
  refine le_trans ?_ hB
  have hV : 0 < (volume K).toReal := lt_of_lt_of_le (mul_pos hσ hd) hX
  rw [div_le_div_iff₀ hV (mul_pos hQ hd)]
  have hQle : 3 * (4 * M₃ * M₂ - (M₃ + M₂ - M₁) ^ 2) ≤ (M₁ + M₂ + M₃) ^ 2 := by
    nlinarith [sq_nonneg (M₁ - M₂), sq_nonneg (M₂ - M₃), sq_nonneg (M₁ - M₃)]
  have ha : (M₁ + M₂ + M₃) * covol p₁ p₂ * ((M₁ + M₂ + M₃) * covol p₁ p₂) ≤
      (volume K).toReal * (volume K).toReal :=
    mul_self_le_mul_self (mul_nonneg hσ.le hd.le) hX
  have hb := mul_le_mul_of_nonneg_right hQle (sq_nonneg (covol p₁ p₂))
  nlinarith

/-- Mahler, Fejes Toth: every centrally symmetric convex body in the plane has lattice packing
density at least sqrt 3 / 2 = 0.866. Two lattices are compared: the lattice of an inscribed
affinely regular hexagon (density vol / (4 covol)), and the tiling lattice of the circumscribed
hexagon with the same edge directions (density at least 3 covol / vol). -/
theorem sqrt_three_div_two_le_density (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    Real.sqrt 3 / 2 ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  obtain ⟨p₁, h1⟩ : ∃ p₁ : E, gauge K p₁ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hg := gauge_pos_of_ne K hK h0 x hx
    refine ⟨(gauge K x)⁻¹ • x, ?_⟩
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']
  obtain ⟨p₂, h2, h3⟩ := exists_hexagon K hK hc h0 hsym p₁ h1
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  have hV : 0 < (volume K).toReal :=
    lt_of_lt_of_le (mul_pos (by norm_num) hd)
      (three_covol_le_volume K hK hc h0 hsym p₁ p₂ h1 h2 h3)
  have hA := density_ge_of_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3
  have hB := density_ge_three_covol_div_vol K hK hc hint hsym p₁ p₂ h1 h2 h3
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases le_or_gt (2 * Real.sqrt 3 * covol p₁ p₂) (volume K).toReal with hbig | hsmall
  · refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    linarith
  · refine le_trans ?_ hB
    rw [le_div_iff₀ hV]
    have h5 := mul_le_mul_of_nonneg_left hsmall.le hs0
    have h6 : Real.sqrt 3 * (2 * Real.sqrt 3 * covol p₁ p₂) = 6 * covol p₁ p₂ := by
      rw [show Real.sqrt 3 * (2 * Real.sqrt 3 * covol p₁ p₂) =
        2 * Real.sqrt 3 ^ 2 * covol p₁ p₂ by ring, hs3]
      ring
    linarith

/-- The lattice packing density of a compact convex set is at most one. -/
theorem latticePackingDensity_le_one (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) :
    latticePackingDensity K ≤ 1 := by
  unfold latticePackingDensity
  apply Real.sSup_le
  · rintro δ ⟨b₁, b₂, hcov, hP, rfl⟩
    exact density_le_one K hK hc b₁ b₂ hcov hP
  · norm_num

open scoped Pointwise

/-- A packing lattice of a larger set packs every subset. -/
theorem packs_mono (K K' : Set E) (h : K ⊆ K') (b₁ b₂ : E) (hP : Packs K' b₁ b₂) :
    Packs K b₁ b₂ := by
  intro v hv hv0
  exact (hP v hv hv0).mono (interior_mono h) (interior_mono (Set.image_mono h))

/-- The lattice packing density is nonnegative. -/
theorem density_nonneg (K : Set E) : 0 ≤ latticePackingDensity K := by
  unfold latticePackingDensity
  apply Real.sSup_nonneg
  rintro δ ⟨b₁, b₂, -, -, rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg (abs_nonneg _)

/-- Monotonicity of the lattice packing density up to the ratio of the areas. -/
theorem density_mono (K K' : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (h : K ⊆ K')
    (hr : 0 < (volume K).toReal) (hr' : 0 < (volume K').toReal) :
    (volume K).toReal / (volume K').toReal * latticePackingDensity K' ≤
      latticePackingDensity K := by
  have hrr : 0 < (volume K).toReal / (volume K').toReal := div_pos hr hr'
  by_cases hne : {δ : ℝ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K' b₁ b₂ ∧
      δ = (volume K').toReal / covol b₁ b₂}.Nonempty
  · have h1 : latticePackingDensity K' ≤
        latticePackingDensity K / ((volume K).toReal / (volume K').toReal) := by
      apply csSup_le hne
      rintro δ' ⟨b₁, b₂, hcov, hP, rfl⟩
      rw [le_div_iff₀ hrr]
      have h2 : (volume K).toReal / covol b₁ b₂ ≤ latticePackingDensity K :=
        le_csSup (bddAbove_density K hK hc) ⟨b₁, b₂, hcov, packs_mono K K' h b₁ b₂ hP, rfl⟩
      have h3 : (volume K').toReal / covol b₁ b₂ * ((volume K).toReal / (volume K').toReal) =
          (volume K).toReal / covol b₁ b₂ := by
        have hr'' := hr'.ne'
        field_simp
      rw [h3]
      exact h2
    calc (volume K).toReal / (volume K').toReal * latticePackingDensity K'
        ≤ (volume K).toReal / (volume K').toReal *
          (latticePackingDensity K / ((volume K).toReal / (volume K').toReal)) :=
          mul_le_mul_of_nonneg_left h1 hrr.le
      _ = latticePackingDensity K := mul_div_cancel₀ _ hrr.ne'
  · have h0 : latticePackingDensity K' = 0 := by
      unfold latticePackingDensity
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rw [h0, mul_zero]
    exact density_nonneg K

/-- Scaling a plane set by t multiplies its area by t squared. -/
theorem volume_smul_body (K : Set E) (t : ℝ) :
    (volume (t • K)).toReal = t ^ 2 * (volume K).toReal := by
  rw [MeasureTheory.Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    abs_of_nonneg (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- Sandwich principle: a lower bound for the density of bodies K' with K in K' in (1 + eps) K,
for every eps, passes to K. -/
theorem density_of_sandwich (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (c : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K' : Set E, K ⊆ K' ∧ K' ⊆ (1 + ε) • K ∧
      c ≤ latticePackingDensity K') :
    c ≤ latticePackingDensity K := by
  have hd0 := density_nonneg K
  by_contra hlt
  rw [not_le] at hlt
  have hcpos : 0 < c := lt_of_le_of_lt hd0 hlt
  have hvpos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hint).ne'
      hK.measure_lt_top.ne
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (c - latticePackingDensity K) / (3 * c) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact div_pos (by linarith) (by linarith)
  have hε1 : ε ≤ 1 / 3 := by
    rw [hε, div_le_iff₀ (by linarith)]
    linarith
  have h7 : 3 * ε * c = c - latticePackingDensity K := by
    rw [hε]
    field_simp
  obtain ⟨K', h1, h2, h3⟩ := h ε hε0
  have hfin : volume ((1 + ε) • K) ≠ ⊤ := (hK.smul (1 + ε)).measure_lt_top.ne
  have hfin' : volume K' ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono h2)
  have hv' : (volume K').toReal ≤ (1 + ε) ^ 2 * (volume K).toReal := by
    rw [← volume_smul_body K (1 + ε)]
    exact ENNReal.toReal_mono hfin (measure_mono h2)
  have hv'pos : 0 < (volume K').toReal :=
    lt_of_lt_of_le hvpos (ENNReal.toReal_mono hfin' (measure_mono h1))
  have hm := density_mono K K' hK hc h1 hvpos hv'pos
  have hratio : 1 / (1 + ε) ^ 2 ≤ (volume K).toReal / (volume K').toReal := by
    rw [div_le_div_iff₀ (by positivity) hv'pos]
    linarith
  have h4 : 1 / (1 + ε) ^ 2 * c ≤ latticePackingDensity K :=
    le_trans (mul_le_mul hratio h3 hcpos.le (div_nonneg hvpos.le hv'pos.le)) hm
  have h5 : c ≤ latticePackingDensity K * (1 + ε) ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h4
    exact h4
  have h6 : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h6 hd0
  have h9 : 3 * ε * latticePackingDensity K < 3 * ε * c :=
    mul_lt_mul_of_pos_left hlt (by linarith)
  linarith

/-- Polygon approximation: a symmetric convex body lies in the convex hull of a finite
symmetric set which lies in a slightly enlarged copy of the body. -/
theorem poly_approx (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Set E, F.Finite ∧ (∀ x ∈ F, -x ∈ F) ∧ K ⊆ convexHull ℝ F ∧
      convexHull ℝ F ⊆ (1 + ε) • K := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hLc : Convex ℝ ((1 + ε) • K) := hc.smul (1 + ε)
  have hKL : K ⊆ interior ((1 + ε) • K) := by
    intro x hx
    have hxi : (1 + ε)⁻¹ • x ∈ interior K := by
      rw [← gauge_lt_one_iff_mem_interior hc h0,
        gauge_smul_of_nonneg (inv_nonneg.mpr h1ε.le), smul_eq_mul]
      have hg : gauge K x ≤ 1 := gauge_le_one_of_mem hx
      have hg0 := gauge_nonneg (s := K) x
      have hi : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hi0 : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1ε
      nlinarith
    rw [interior_smul₀ h1ε.ne']
    refine ⟨(1 + ε)⁻¹ • x, hxi, ?_⟩
    change (1 + ε) • ((1 + ε)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ h1ε.ne', one_smul]
  have hloc : ∀ x ∈ K, ∃ S : Set E, S.Finite ∧ x ∈ interior (convexHull ℝ S) ∧
      convexHull ℝ S ⊆ (1 + ε) • K := by
    intro x hx
    obtain ⟨b, hb1, hb2⟩ :=
      exists_mem_interior_convexHull_affineBasis (isOpen_interior.mem_nhds (hKL hx))
    exact ⟨Set.range b, Set.finite_range _, hb1, hb2.trans interior_subset⟩
  choose! S hS1 hS2 hS3 using hloc
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover (fun x => interior (convexHull ℝ (S x)))
    (fun x hx => isOpen_interior.mem_nhds (hS2 x hx))
  have hF₀fin : (⋃ x ∈ (t : Set E), S x).Finite :=
    t.finite_toSet.biUnion (fun x hx => hS1 x (ht x hx))
  have hF₀L : (⋃ x ∈ (t : Set E), S x) ⊆ (1 + ε) • K := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact hS3 x (ht x hx) (subset_convexHull ℝ _ hy)
  have hKF₀ : K ⊆ convexHull ℝ (⋃ x ∈ (t : Set E), S x) := by
    intro y hy
    have h5 := hcover hy
    simp only [Set.mem_iUnion] at h5
    obtain ⟨x, hx, hyx⟩ := h5
    have h6 : S x ⊆ ⋃ x ∈ (t : Set E), S x := by
      intro z hz
      simp only [Set.mem_iUnion]
      exact ⟨x, hx, hz⟩
    exact convexHull_mono h6 (interior_subset hyx)
  have hLsym : ∀ y ∈ (1 + ε) • K, -y ∈ (1 + ε) • K := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨-z, hsym z hz, smul_neg _ _⟩
  refine ⟨(⋃ x ∈ (t : Set E), S x) ∪ (fun y => -y) '' (⋃ x ∈ (t : Set E), S x),
    hF₀fin.union (hF₀fin.image _), ?_, ?_, ?_⟩
  · rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Or.inr ⟨x, hx, rfl⟩
    · left
      rw [neg_neg]
      exact hy
  · exact hKF₀.trans (convexHull_mono Set.subset_union_left)
  · apply convexHull_min _ hLc
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hF₀L hx
    · exact hLsym y (hF₀L hy)

/-- The conjecture for a body, from its inscribed-hexagon form. -/
theorem density_of_hex (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hhex : ∃ p₁ p₂ : E, p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₂ - p₁ ∈ frontier K ∧
      covol p₁ p₂ ≠ 0 ∧ smoothedOctagonDensity ≤ (volume K).toReal / (4 * covol p₁ p₂)) :
    smoothedOctagonDensity ≤ latticePackingDensity K := by
  obtain ⟨b₁, b₂, hcov, hadm, hd⟩ := core K hc hint hsym hhex
  have hP := packs_of_half_notMem K hc hsym b₁ b₂ hadm
  exact hd.trans (le_csSup (bddAbove_density K hK hc) ⟨b₁, b₂, hcov, hP, rfl⟩)

/-- Numerical bounds for the density of the smoothed octagon. -/
theorem smoothedOctagonDensity_bounds :
    (9 / 10 : ℝ) < smoothedOctagonDensity ∧ smoothedOctagonDensity < 181 / 200 := by
  have hs2a : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2b : Real.sqrt 2 < (1.4143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hden : 0 < 2 * Real.sqrt 2 - 1 := by linarith
  unfold smoothedOctagonDensity
  constructor
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_iff₀ hden]
    linarith

/-- The proved Mahler bound is strictly below the conjectured constant: the gap that the open
core has to close. -/
theorem sqrt_three_div_two_lt_smoothedOctagonDensity :
    Real.sqrt 3 / 2 < smoothedOctagonDensity := by
  have h3 : Real.sqrt 3 < (1.8 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith [smoothedOctagonDensity_bounds.1]

/-- A plane vector whose coordinates have squares summing to one has norm one. -/
theorem norm_eq_one_of (x : E) (h : x 0 ^ 2 + x 1 ^ 2 = 1) : ‖x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, h, Real.sqrt_one]

/-- Example: the conjectured inequality holds for the Euclidean unit disc (lattice of the
inscribed regular hexagon, density pi / sqrt 12 = 0.9069). -/
theorem reinhardt_closedBall :
    smoothedOctagonDensity ≤ latticePackingDensity (Metric.closedBall (0 : E) 1) := by
  have hK : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hc : Convex ℝ (Metric.closedBall (0 : E) 1) := convex_closedBall 0 1
  have hint : (interior (Metric.closedBall (0 : E) 1)).Nonempty := by
    rw [interior_closedBall 0 (by norm_num : (1 : ℝ) ≠ 0)]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  have hsym : ∀ x ∈ Metric.closedBall (0 : E) 1, -x ∈ Metric.closedBall (0 : E) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [norm_neg]
  have hg : ∀ x : E, gauge (Metric.closedBall (0 : E) 1) x = ‖x‖ := fun x => by
    rw [gauge_closedBall zero_le_one, div_one]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  obtain ⟨p₁, hp₁⟩ : ∃ p : E, p = !₂[1, 0] := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p : E, p = !₂[1 / 2, Real.sqrt 3 / 2] := ⟨_, rfl⟩
  have a0 : p₁ 0 = 1 := by simp [hp₁]
  have a1 : p₁ 1 = 0 := by simp [hp₁]
  have b0 : p₂ 0 = 1 / 2 := by simp [hp₂]
  have b1 : p₂ 1 = Real.sqrt 3 / 2 := by simp [hp₂]
  have h1 : gauge (Metric.closedBall (0 : E) 1) p₁ = 1 := by
    rw [hg]
    apply norm_eq_one_of
    rw [a0, a1]
    norm_num
  have h2 : gauge (Metric.closedBall (0 : E) 1) p₂ = 1 := by
    rw [hg]
    apply norm_eq_one_of
    rw [b0, b1]
    nlinarith
  have h3 : gauge (Metric.closedBall (0 : E) 1) (p₂ - p₁) = 1 := by
    rw [hg]
    apply norm_eq_one_of
    rw [PiLp.sub_apply, PiLp.sub_apply, a0, a1, b0, b1]
    nlinarith
  have hcv : covol p₁ p₂ = Real.sqrt 3 / 2 := by
    unfold covol
    rw [a0, a1, b0, b1, one_mul, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
  have hvol : (volume (Metric.closedBall (0 : E) 1)).toReal = Real.pi := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    simp [Real.pi_pos.le]
  have hA := density_ge_of_hexagon _ hK hc hint hsym p₁ p₂ h1 h2 h3
  rw [hvol, hcv] at hA
  refine le_trans ?_ hA
  have hc905 := smoothedOctagonDensity_bounds.2
  have hc9 := smoothedOctagonDensity_bounds.1
  have h3' : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi := Real.pi_gt_d2
  have hs3pos : 0 < Real.sqrt 3 := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h] at hs3
      norm_num at hs3
    · exact h
  rw [le_div_iff₀ (by positivity)]
  have h5 : smoothedOctagonDensity * Real.sqrt 3 < 181 / 200 * 1.7321 :=
    mul_lt_mul'' hc905 h3' (by linarith) hs0
  nlinarith

/-- A level line of the first coordinate is a null set. -/
theorem volume_coA_level (e₁ e₂ : E) (hD : cr e₁ e₂ ≠ 0) (k : ℝ) :
    volume {y : E | coA e₁ e₂ y = k} = 0 := by
  have hsub : {y : E | coA e₁ e₂ y = k} ⊆
      (fun y : E => -(k • e₁) + y) ⁻¹' (Submodule.span ℝ {e₂} : Set E) := by
    intro y hy
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = a • e₁ + b • e₂ := ⟨_, _, co_expand e₁ e₂ y hD⟩
    have hy' : coA e₁ e₂ (a • e₁ + b • e₂) = k := hy
    rw [coA_combo e₁ e₂ hD] at hy'
    subst hy'
    change -(a • e₁) + (a • e₁ + b • e₂) ∈ (Submodule.span ℝ {e₂} : Set E)
    have h : -(a • e₁) + (a • e₁ + b • e₂) = b • e₂ := by abel
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add]
  exact volume_span_singleton _

/-- A level line of the second coordinate is a null set. -/
theorem volume_coB_level (e₁ e₂ : E) (hD : cr e₁ e₂ ≠ 0) (k : ℝ) :
    volume {y : E | coB e₁ e₂ y = k} = 0 := by
  have hsub : {y : E | coB e₁ e₂ y = k} ⊆
      (fun y : E => -(k • e₂) + y) ⁻¹' (Submodule.span ℝ {e₁} : Set E) := by
    intro y hy
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = a • e₁ + b • e₂ := ⟨_, _, co_expand e₁ e₂ y hD⟩
    have hy' : coB e₁ e₂ (a • e₁ + b • e₂) = k := hy
    rw [coB_combo e₁ e₂ hD] at hy'
    subst hy'
    change -(b • e₂) + (a • e₁ + b • e₂) ∈ (Submodule.span ℝ {e₁} : Set E)
    have h : -(b • e₂) + (a • e₁ + b • e₂) = a • e₁ := by abel
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add]
  exact volume_span_singleton _

/-- A level line of the sum of the coordinates is a null set. -/
theorem volume_coAB_level (e₁ e₂ : E) (hD : cr e₁ e₂ ≠ 0) (k : ℝ) :
    volume {y : E | coA e₁ e₂ y + coB e₁ e₂ y = k} = 0 := by
  have hsub : {y : E | coA e₁ e₂ y + coB e₁ e₂ y = k} ⊆
      (fun y : E => -(k • e₂) + y) ⁻¹' (Submodule.span ℝ {e₁ - e₂} : Set E) := by
    intro y hy
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, y = a • e₁ + b • e₂ := ⟨_, _, co_expand e₁ e₂ y hD⟩
    have hy' : coA e₁ e₂ (a • e₁ + b • e₂) + coB e₁ e₂ (a • e₁ + b • e₂) = k := hy
    rw [coA_combo e₁ e₂ hD, coB_combo e₁ e₂ hD] at hy'
    subst hy'
    change -((a + b) • e₂) + (a • e₁ + b • e₂) ∈ (Submodule.span ℝ {e₁ - e₂} : Set E)
    have h : -((a + b) • e₂) + (a • e₁ + b • e₂) = a • (e₁ - e₂) := by module
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add]
  exact volume_span_singleton _

/-- Points of a translated parallelogram. -/
theorem mem_shifted_pp (v₀ g g' y : E) (hy : -v₀ + y ∈ parallelepiped ![g, g']) :
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ y = v₀ + s • g + t • g' := by
  rw [mem_parallelepiped_iff] at hy
  obtain ⟨t, ht, hyt⟩ := hy
  rw [Fin.sum_univ_two] at hyt
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hyt
  refine ⟨t 0, t 1, ht.1 0, ht.2 0, ht.1 1, ht.2 1, ?_⟩
  have h : y = v₀ + (-v₀ + y) := by abel
  rw [h, hyt]
  abel

/-- A set containing a centrally symmetric hexagon (three strips in the coordinates of a basis
e1, e2) has area at least the area of the hexagon (three translated parallelograms). -/
theorem strip_hexagon_volume_le (K : Set E) (e₁ e₂ : E) (A B C : ℝ)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B)
    (hcov : covol e₁ e₂ ≠ 0)
    (hsub : ∀ a c : ℝ, |a| ≤ A → |c| ≤ C → |a + c| ≤ B → a • e₁ + c • e₂ ∈ K) :
    ENNReal.ofReal ((4 * A * C - (A + C - B) ^ 2) * covol e₁ e₂) ≤ volume K := by
  have hD := cr_ne_zero_of_covol e₁ e₂ hcov
  have hd0 : 0 ≤ covol e₁ e₂ := abs_nonneg _
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = A + C - B := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have huA : u ≤ 2 * A := by rw [hu]; linarith
  have huC : u ≤ 2 * C := by rw [hu]; linarith
  have hBu : B = A + C - u := by rw [hu]; ring
  rw [← hu]
  obtain ⟨v₀, hv₀⟩ : ∃ v : E, v = A • e₁ + (-C) • e₂ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g : E, g = (2 * C - u) • e₂ := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : E, g = (-u) • e₁ + u • e₂ := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ g : E, g = (-(2 * A - u)) • e₁ := ⟨_, rfl⟩
  have c1 : ∀ y : E, y ∈ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        y = (A - t * u) • e₁ + (-C + s * (2 * C - u) + t * u) • e₂ := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := mem_shifted_pp v₀ g₁ g₂ y hy
    refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
    rw [hv₀, hg₁, hg₂]
    module
  have c2 : ∀ y : E, y ∈ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        y = (A - s * u - t * (2 * A - u)) • e₁ + (-C + s * u) • e₂ := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := mem_shifted_pp v₀ g₂ g₃ y hy
    refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
    rw [hv₀, hg₂, hg₃]
    module
  have c3 : ∀ y : E, y ∈ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
        y = (A - u - t * (2 * A - u)) • e₁ + (-C + u + s * (2 * C - u)) • e₂ := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := mem_shifted_pp (v₀ + g₂) g₁ g₃ y hy
    refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
    rw [hv₀, hg₁, hg₂, hg₃]
    module
  have s1 : ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ⊆ K := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := c1 y hy
    have p1 : 0 ≤ t * u := mul_nonneg ht0 hu0
    have p2 : t * u ≤ u := by nlinarith
    have p3 : 0 ≤ s * (2 * C - u) := mul_nonneg hs0 (by linarith)
    have p4 : s * (2 * C - u) ≤ 2 * C - u := by nlinarith
    exact hsub _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  have s2 : ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) ⊆ K := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := c2 y hy
    have p1 : 0 ≤ s * u := mul_nonneg hs0 hu0
    have p2 : s * u ≤ u := by nlinarith
    have p3 : 0 ≤ t * (2 * A - u) := mul_nonneg ht0 (by linarith)
    have p4 : t * (2 * A - u) ≤ 2 * A - u := by nlinarith
    exact hsub _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  have s3 : ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) ⊆ K := by
    intro y hy
    obtain ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩ := c3 y hy
    have p1 : 0 ≤ s * (2 * C - u) := mul_nonneg hs0 (by linarith)
    have p2 : s * (2 * C - u) ≤ 2 * C - u := by nlinarith
    have p3 : 0 ≤ t * (2 * A - u) := mul_nonneg ht0 (by linarith)
    have p4 : t * (2 * A - u) ≤ 2 * A - u := by nlinarith
    exact hsub _ _ (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  have d12 : ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∩ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) ⊆ {y : E | coA e₁ e₂ y + coB e₁ e₂ y = A - C} := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨s, t, hs0, hs1, ht0, ht1, e1⟩ := c1 y hy1
    obtain ⟨s', t', hs0', hs1', ht0', ht1', e2⟩ := c2 y hy2
    have f1 : coA e₁ e₂ y + coB e₁ e₂ y = A - C + s * (2 * C - u) := by
      rw [e1, coA_combo e₁ e₂ hD, coB_combo e₁ e₂ hD]
      ring
    have f2 : coA e₁ e₂ y + coB e₁ e₂ y = A - C - t' * (2 * A - u) := by
      rw [e2, coA_combo e₁ e₂ hD, coB_combo e₁ e₂ hD]
      ring
    have p1 : 0 ≤ s * (2 * C - u) := mul_nonneg hs0 (by linarith)
    have p2 : 0 ≤ t' * (2 * A - u) := mul_nonneg ht0' (by linarith)
    change coA e₁ e₂ y + coB e₁ e₂ y = A - C
    linarith
  have d13 : ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∩ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) ⊆ {y : E | coA e₁ e₂ y = A - u} := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨s, t, hs0, hs1, ht0, ht1, e1⟩ := c1 y hy1
    obtain ⟨s', t', hs0', hs1', ht0', ht1', e2⟩ := c3 y hy2
    have f1 : coA e₁ e₂ y = A - t * u := by
      rw [e1, coA_combo e₁ e₂ hD]
    have f2 : coA e₁ e₂ y = A - u - t' * (2 * A - u) := by
      rw [e2, coA_combo e₁ e₂ hD]
    have p1 : t * u ≤ u := by nlinarith
    have p2 : 0 ≤ t' * (2 * A - u) := mul_nonneg ht0' (by linarith)
    change coA e₁ e₂ y = A - u
    linarith
  have d23 : ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) ∩ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) ⊆ {y : E | coB e₁ e₂ y = u - C} := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨s, t, hs0, hs1, ht0, ht1, e1⟩ := c2 y hy1
    obtain ⟨s', t', hs0', hs1', ht0', ht1', e2⟩ := c3 y hy2
    have f1 : coB e₁ e₂ y = -C + s * u := by
      rw [e1, coB_combo e₁ e₂ hD]
    have f2 : coB e₁ e₂ y = -C + u + s' * (2 * C - u) := by
      rw [e2, coB_combo e₁ e₂ hD]
    have p1 : s * u ≤ u := by nlinarith
    have p2 : 0 ≤ s' * (2 * C - u) := mul_nonneg hs0' (by linarith)
    change coB e₁ e₂ y = u - C
    linarith
  have v1 : volume ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) = ENNReal.ofReal ((2 * C - u) * u * covol e₁ e₂) := by
    rw [measure_preimage_add, volume_parallelepiped_eq]
    congr 1
    unfold covol
    rw [hg₁, hg₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (2 * C - u) * e₂ 0 * (-u * e₁ 1 + u * e₂ 1) -
        (2 * C - u) * e₂ 1 * (-u * e₁ 0 + u * e₂ 0) =
        ((2 * C - u) * u) * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (by linarith) hu0)]
  have v2 : volume ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) = ENNReal.ofReal (u * (2 * A - u) * covol e₁ e₂) := by
    rw [measure_preimage_add, volume_parallelepiped_eq]
    congr 1
    unfold covol
    rw [hg₂, hg₃]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (-u * e₁ 0 + u * e₂ 0) * (-(2 * A - u) * e₁ 1) -
        (-u * e₁ 1 + u * e₂ 1) * (-(2 * A - u) * e₁ 0) =
        (u * (2 * A - u)) * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg hu0 (by linarith))]
  have v3 : volume ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) = ENNReal.ofReal ((2 * C - u) * (2 * A - u) * covol e₁ e₂) := by
    rw [measure_preimage_add, volume_parallelepiped_eq]
    congr 1
    unfold covol
    rw [hg₁, hg₃]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (2 * C - u) * e₂ 0 * (-(2 * A - u) * e₁ 1) -
        (2 * C - u) * e₂ 1 * (-(2 * A - u) * e₁ 0) =
        ((2 * C - u) * (2 * A - u)) * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) by ring, abs_mul,
      abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  have n2 : NullMeasurableSet ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) volume :=
    ((convex_parallelepiped _).translate_preimage_right _).nullMeasurableSet volume
  have n3 : NullMeasurableSet ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) volume :=
    ((convex_parallelepiped _).translate_preimage_right _).nullMeasurableSet volume
  have hU12 : volume (((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∪ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃])) = volume ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) + volume ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) :=
    measure_union₀ n2 (measure_mono_null d12 (volume_coAB_level e₁ e₂ hD _))
  have hU123 : volume (((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∪ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) ∪ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃])) =
      volume (((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∪ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃])) + volume ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃]) := by
    apply measure_union₀ n3
    change volume ((((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∪ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃])) ∩ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃])) = 0
    rw [Set.union_inter_distrib_right]
    exact measure_union_null (measure_mono_null d13 (volume_coA_level e₁ e₂ hD _))
      (measure_mono_null d23 (volume_coB_level e₁ e₂ hD _))
  have hle : volume (((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₁, g₂]) ∪ ((fun y : E => -v₀ + y) ⁻¹' parallelepiped ![g₂, g₃]) ∪ ((fun y : E => -(v₀ + g₂) + y) ⁻¹' parallelepiped ![g₁, g₃])) ≤ volume K :=
    measure_mono (Set.union_subset (Set.union_subset s1 s2) s3)
  rw [hU123, hU12, v1, v2, v3] at hle
  have a1 : 0 ≤ (2 * C - u) * u * covol e₁ e₂ :=
    mul_nonneg (mul_nonneg (by linarith) hu0) hd0
  have a2 : 0 ≤ u * (2 * A - u) * covol e₁ e₂ :=
    mul_nonneg (mul_nonneg hu0 (by linarith)) hd0
  have a3 : 0 ≤ (2 * C - u) * (2 * A - u) * covol e₁ e₂ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hd0
  have e : ENNReal.ofReal ((4 * A * C - u ^ 2) * covol e₁ e₂) =
      ENNReal.ofReal ((2 * C - u) * u * covol e₁ e₂) +
        ENNReal.ofReal (u * (2 * A - u) * covol e₁ e₂) +
        ENNReal.ofReal ((2 * C - u) * (2 * A - u) * covol e₁ e₂) := by
    rw [← ENNReal.ofReal_add a1 a2, ← ENNReal.ofReal_add (by linarith) a3]
    congr 1
    ring
  rw [e]
  exact hle

/-- A centrally symmetric hexagon or parallelogram (a body that is exactly cut out by three
strips) has lattice packing density at least one: it tiles the plane. -/
theorem one_le_density_of_hexagon_body (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (e₁ e₂ : E) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B)
    (hKs : ∀ a c : ℝ, a • e₁ + c • e₂ ∈ K → |a| ≤ A ∧ |c| ≤ C ∧ |a + c| ≤ B)
    (hsub : ∀ a c : ℝ, |a| ≤ A → |c| ≤ C → |a + c| ≤ B → a • e₁ + c • e₂ ∈ K)
    (hcov : covol e₁ e₂ ≠ 0) : 1 ≤ latticePackingDensity K := by
  have hQ := strip_area_pos A B C hA hB hC h1 h2 h3
  have hB' := density_ge_of_strip K hK hc hint hsym e₁ e₂ A B C hA hB hC h1 h2 h3 hKs hcov hQ
  have hv := strip_hexagon_volume_le K e₁ e₂ A B C h1 h2 h3 hcov hsub
  have hfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hv' : (4 * A * C - (A + C - B) ^ 2) * covol e₁ e₂ ≤ (volume K).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hv
  have hpos : 0 < (4 * A * C - (A + C - B) ^ 2) * covol e₁ e₂ :=
    mul_pos hQ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov))
  refine le_trans ?_ hB'
  rw [le_div_iff₀ hpos, one_mul]
  exact hv'

/-- The conjectured inequality for centrally symmetric hexagons and parallelograms. -/
theorem reinhardt_of_hexagon_body (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (e₁ e₂ : E) (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h1 : B ≤ A + C) (h2 : A ≤ B + C) (h3 : C ≤ A + B)
    (hKs : ∀ a c : ℝ, a • e₁ + c • e₂ ∈ K → |a| ≤ A ∧ |c| ≤ C ∧ |a + c| ≤ B)
    (hsub : ∀ a c : ℝ, |a| ≤ A → |c| ≤ C → |a + c| ≤ B → a • e₁ + c • e₂ ∈ K)
    (hcov : covol e₁ e₂ ≠ 0) : smoothedOctagonDensity ≤ latticePackingDensity K := by
  have h := one_le_density_of_hexagon_body K hK hc hint hsym e₁ e₂ A B C hA hB hC h1 h2 h3
    hKs hsub hcov
  linarith [smoothedOctagonDensity_bounds.2]

/-- Covolume of the images of two vectors under a linear equivalence. -/
theorem covol_map (M : E ≃L[ℝ] E) (b₁ b₂ : E) :
    covol (M b₁) (M b₂) = |LinearMap.det (M : E →ₗ[ℝ] E)| * covol b₁ b₂ := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp (M : E →ₗ[ℝ] E) ![b₁, b₂]
  have hcomp : (⇑(M : E →ₗ[ℝ] E) ∘ ![b₁, b₂]) = ![M b₁, M b₂] := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp, det_eq, det_eq] at h
  unfold covol
  rw [h, abs_mul]

/-- A linear equivalence maps packing lattices to packing lattices. -/
theorem packs_image (M : E ≃L[ℝ] E) (K : Set E) (b₁ b₂ : E) (hP : Packs K b₁ b₂) :
    Packs (M '' K) (M b₁) (M b₂) := by
  rintro v' ⟨m, n, rfl⟩ hv0
  have hv : (m : ℝ) • b₁ + (n : ℝ) • b₂ ∈ lattice b₁ b₂ := ⟨m, n, rfl⟩
  have hMv : (m : ℝ) • M b₁ + (n : ℝ) • M b₂ = M ((m : ℝ) • b₁ + (n : ℝ) • b₂) := by
    rw [map_add, map_smul, map_smul]
  have hv0' : (m : ℝ) • b₁ + (n : ℝ) • b₂ ≠ 0 := by
    intro h0
    apply hv0
    rw [hMv, h0, map_zero]
  have hd := hP _ hv hv0'
  have himg : (fun x => x + ((m : ℝ) • M b₁ + (n : ℝ) • M b₂)) '' (M '' K) =
      M '' ((fun x => x + ((m : ℝ) • b₁ + (n : ℝ) • b₂)) '' K) := by
    rw [hMv]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x + ((m : ℝ) • b₁ + (n : ℝ) • b₂), ⟨x, hx, rfl⟩, map_add M _ _⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨M x, ⟨x, hx, rfl⟩, (map_add M _ _).symm⟩
  have hint : ∀ S : Set E, interior (M '' S) = M '' interior S :=
    fun S => (M.toHomeomorph.image_interior S).symm
  rw [himg, hint, hint]
  exact (Set.disjoint_image_iff M.injective).mpr hd

/-- Linear images do not decrease the lattice packing density (hence preserve it). -/
theorem density_image_ge (M : E ≃L[ℝ] E) (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) :
    latticePackingDensity K ≤ latticePackingDensity (M '' K) := by
  have hK' : IsCompact (M '' K) := hK.image M.continuous
  have hc' : Convex ℝ (M '' K) := hc.linear_image (M : E →ₗ[ℝ] E)
  by_cases hne : {δ : ℝ | ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      δ = (volume K).toReal / covol b₁ b₂}.Nonempty
  · apply csSup_le hne
    rintro δ ⟨b₁, b₂, hcov, hP, rfl⟩
    have hdet : LinearMap.det (M : E →ₗ[ℝ] E) ≠ 0 :=
      (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
    have hcv := covol_map M b₁ b₂
    have hvol : (volume (M '' K)).toReal =
        |LinearMap.det (M : E →ₗ[ℝ] E)| * (volume K).toReal := by
      rw [Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _)]
    have hcov' : covol (M b₁) (M b₂) ≠ 0 := by
      rw [hcv]
      exact mul_ne_zero (abs_ne_zero.mpr hdet) hcov
    have hmem : (volume (M '' K)).toReal / covol (M b₁) (M b₂) ≤
        latticePackingDensity (M '' K) :=
      le_csSup (bddAbove_density (M '' K) hK' hc')
        ⟨M b₁, M b₂, hcov', packs_image M K b₁ b₂ hP, rfl⟩
    have heq : (volume (M '' K)).toReal / covol (M b₁) (M b₂) =
        (volume K).toReal / covol b₁ b₂ := by
      rw [hvol, hcv, mul_div_mul_left _ _ (abs_ne_zero.mpr hdet)]
    rw [heq] at hmem
    exact hmem
  · have h0 : latticePackingDensity K = 0 := by
      unfold latticePackingDensity
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rw [h0]
    exact density_nonneg _

/-- The lattice packing density is invariant under linear equivalences. -/
theorem density_image_eq (M : E ≃L[ℝ] E) (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) :
    latticePackingDensity (M '' K) = latticePackingDensity K := by
  apply le_antisymm
  · have h := density_image_ge M.symm (M '' K) (hK.image M.continuous)
      (hc.linear_image (M : E →ₗ[ℝ] E))
    rwa [ContinuousLinearEquiv.symm_image_image] at h
  · exact density_image_ge M K hK hc

/-- Example: the conjectured inequality holds for every ellipse centred at the origin (linear
image of the unit disc). -/
theorem reinhardt_ellipse (L : E ≃L[ℝ] E) :
    smoothedOctagonDensity ≤ latticePackingDensity (L '' Metric.closedBall (0 : E) 1) := by
  rw [density_image_eq L _ (isCompact_closedBall 0 1) (convex_closedBall 0 1)]
  exact reinhardt_closedBall

/-- A linear equivalence sending two independent vectors to two adjacent vertices of the
regular hexagon. -/
theorem exists_normalizing_map (p₁ p₂ : E) (hcov : covol p₁ p₂ ≠ 0) :
    ∃ L : E ≃L[ℝ] E, L p₁ = !₂[1, 0] ∧ L p₂ = !₂[1 / 2, Real.sqrt 3 / 2] := by
  obtain ⟨q₁, hq₁⟩ : ∃ q : E, q = !₂[1, 0] := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q : E, q = !₂[1 / 2, Real.sqrt 3 / 2] := ⟨_, rfl⟩
  rw [← hq₁, ← hq₂]
  have a0 : q₁ 0 = 1 := by simp [hq₁]
  have a1 : q₁ 1 = 0 := by simp [hq₁]
  have b1 : q₂ 1 = Real.sqrt 3 / 2 := by simp [hq₂]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hunit : IsUnit ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![p₁, p₂]) := by
    rw [isUnit_iff_ne_zero, det_eq]
    exact cr_ne_zero_of_covol p₁ p₂ hcov
  have hunit' : IsUnit ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![q₁, q₂]) := by
    rw [isUnit_iff_ne_zero, det_eq, a0, a1, b1]
    have h : 0 < 1 * (Real.sqrt 3 / 2) - 0 * q₂ 0 := by linarith
    exact h.ne'
  obtain ⟨hli, hsp⟩ :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.is_basis_iff_det.mpr hunit
  obtain ⟨hli', hsp'⟩ :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.is_basis_iff_det.mpr hunit'
  have hbv : (⇑(Module.Basis.mk hli hsp.ge) : Fin 2 → E) = ![p₁, p₂] :=
    Module.Basis.coe_mk hli hsp.ge
  have hbv' : (⇑(Module.Basis.mk hli' hsp'.ge) : Fin 2 → E) = ![q₁, q₂] :=
    Module.Basis.coe_mk hli' hsp'.ge
  refine ⟨((Module.Basis.mk hli hsp.ge).equiv (Module.Basis.mk hli' hsp'.ge)
    (Equiv.refl _)).toContinuousLinearEquiv, ?_, ?_⟩
  · have h := (Module.Basis.mk hli hsp.ge).equiv_apply 0 (Module.Basis.mk hli' hsp'.ge)
      (Equiv.refl _)
    rw [hbv, hbv'] at h
    simpa using h
  · have h := (Module.Basis.mk hli hsp.ge).equiv_apply 1 (Module.Basis.mk hli' hsp'.ge)
      (Equiv.refl _)
    rw [hbv, hbv'] at h
    simpa using h

/-- Cone estimate for two points of K whose sum is not interior. -/
theorem gauge_two_cone (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E)) (x y : E)
    (hx : gauge K x ≤ 1) (hy : gauge K y ≤ 1) (hxy : 1 ≤ gauge K (x + y)) (a b : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ gauge K (a • x + b • y) := by
  rcases le_total b a with h | h
  · have heq : a • (x + y) = (a • x + b • y) + (a - b) • y := by module
    have h4 := gauge_combo_le K hc h0 (a • x + b • y) y 1 (a - b) zero_le_one (by linarith)
    rw [one_smul, ← heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left hxy (by linarith : (0 : ℝ) ≤ a)
    have h6 := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ a - b)
    linarith
  · have heq : b • (x + y) = (a • x + b • y) + (b - a) • x := by module
    have h4 := gauge_combo_le K hc h0 (a • x + b • y) x 1 (b - a) zero_le_one (by linarith)
    rw [one_smul, ← heq, gauge_smul_of_nonneg (by linarith), smul_eq_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left hxy (by linarith : (0 : ℝ) ≤ b)
    have h6 := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ b - a)
    linarith

/-- Two-point admissibility criterion (classical): a lattice with a basis p, q on the boundary
of a symmetric convex body is admissible as soon as p + q and q - p are not interior points. -/
theorem gauge_lattice_ge_one_of_two (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p q : E) (hp : gauge K p = 1) (hq : gauge K q = 1)
    (hs : 1 ≤ gauge K (p + q)) (hd : 1 ≤ gauge K (q - p)) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    1 ≤ gauge K ((m : ℝ) • p + (n : ℝ) • q) := by
  have hnp : gauge K (-p) = 1 := by rw [gauge_neg hsym, hp]
  have hnq : gauge K (-q) = 1 := by rw [gauge_neg hsym, hq]
  have hline : ∀ (z : E), gauge K z = 1 → ∀ k : ℤ, k ≠ 0 → 1 ≤ gauge K ((k : ℝ) • z) := by
    intro z hz k hk
    rcases lt_or_gt_of_ne hk with h | h
    · have hk' : (1 : ℝ) ≤ -(k : ℝ) := by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        linarith
      have heq : (k : ℝ) • z = -((-(k : ℝ)) • z) := by rw [neg_smul, neg_neg]
      rw [heq, gauge_neg hsym, gauge_smul_of_nonneg (by linarith), hz, smul_eq_mul, mul_one]
      exact hk'
    · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      rw [gauge_smul_of_nonneg (by linarith), hz, smul_eq_mul, mul_one]
      exact hk'
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hm' : (1 : ℝ) ≤ -(m : ℝ) := by
      have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      linarith
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have hn' : (1 : ℝ) ≤ -(n : ℝ) := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        linarith
      have hxy : 1 ≤ gauge K (-p + -q) := by
        have h : -p + -q = -(p + q) := by abel
        rw [h, gauge_neg hsym]
        exact hs
      have h := gauge_two_cone K hc h0 (-p) (-q) hnp.le hnq.le hxy _ _ hm' hn'
      have heq : (-(m : ℝ)) • (-p) + (-(n : ℝ)) • (-q) = (m : ℝ) • p + (n : ℝ) • q := by module
      rwa [heq] at h
    · subst hn
      have h := hline p hp m (by omega)
      simpa using h
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hxy : 1 ≤ gauge K (-p + q) := by
        have h : -p + q = q - p := by abel
        rw [h]
        exact hd
      have h := gauge_two_cone K hc h0 (-p) q hnp.le hq.le hxy _ _ hm' hn'
      have heq : (-(m : ℝ)) • (-p) + (n : ℝ) • q = (m : ℝ) • p + (n : ℝ) • q := by module
      rwa [heq] at h
  · subst hm
    have hn0 : n ≠ 0 := by
      rcases hmn with h | h
      · exact absurd rfl h
      · exact h
    have h := hline q hq n hn0
    simpa using h
  · have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    rcases lt_trichotomy n 0 with hn | hn | hn
    · have hn' : (1 : ℝ) ≤ -(n : ℝ) := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        linarith
      have hxy : 1 ≤ gauge K (p + -q) := by
        have h : p + -q = -(q - p) := by abel
        rw [h, gauge_neg hsym]
        exact hd
      have h := gauge_two_cone K hc h0 p (-q) hp.le hnq.le hxy _ _ hm' hn'
      have heq : (m : ℝ) • p + (-(n : ℝ)) • (-q) = (m : ℝ) • p + (n : ℝ) • q := by module
      rwa [heq] at h
    · subst hn
      have h := hline p hp m (by omega)
      simpa using h
    · have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact gauge_two_cone K hc h0 p q hp.le hq.le hs _ _ hm' hn'

/-- Density bound from a two-point lattice: if p, q lie on the boundary of K and p + q, q - p
are not interior points, the lattice generated by 2 p and 2 q packs K. -/
theorem density_ge_of_two_point (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p q : E)
    (hp : gauge K p = 1) (hq : gauge K q = 1) (hs : 1 ≤ gauge K (p + q))
    (hd : 1 ≤ gauge K (q - p)) (hcov : covol p q ≠ 0) :
    (volume K).toReal / (4 * covol p q) ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hadm : ∀ v ∈ lattice ((2 : ℝ) • p) ((2 : ℝ) • q), v ≠ 0 →
      (2 : ℝ)⁻¹ • v ∉ interior K := by
    rintro v ⟨m, n, rfl⟩ hv hmem
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      obtain ⟨rfl, rfl⟩ := h
      apply hv
      rw [Int.cast_zero, zero_smul, zero_smul, add_zero]
    have hge := gauge_lattice_ge_one_of_two K hc h0 hsym p q hp hq hs hd m n hmn
    have hlt := (gauge_lt_one_iff_mem_interior hc h0).mpr hmem
    have heq : (2 : ℝ)⁻¹ • ((m : ℝ) • (2 : ℝ) • p + (n : ℝ) • (2 : ℝ) • q) =
        (m : ℝ) • p + (n : ℝ) • q := by
      module
    rw [heq] at hlt
    linarith
  have hP := packs_of_half_notMem K hc hsym _ _ hadm
  have hcov2 : covol ((2 : ℝ) • p) ((2 : ℝ) • q) ≠ 0 := by
    rw [covol_two_smul]
    exact mul_ne_zero (by norm_num) hcov
  have hle := le_csSup (bddAbove_density K hK hc) ⟨_, _, hcov2, hP, rfl⟩
  rwa [covol_two_smul] at hle

/-- A smallest inscribed affinely regular hexagon exists (compactness). -/
theorem exists_min_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
        covol p₁ p₂ ≤ covol q₁ q₂ := by
  have hg : Continuous (gauge K) := continuous_gauge hc h0
  have hmemK : ∀ z : E, gauge K z ≤ 1 → z ∈ K := fun z hz => by
    rw [← hK.isClosed.closure_eq]
    exact (gauge_le_one_iff_mem_closure hc h0).mp hz
  have hScl : IsClosed {x : E × E | gauge K x.1 = 1 ∧ gauge K x.2 = 1 ∧
      gauge K (x.2 - x.1) = 1} :=
    (isClosed_eq (hg.comp continuous_fst) continuous_const).and
      ((isClosed_eq (hg.comp continuous_snd) continuous_const).and
        (isClosed_eq (hg.comp (continuous_snd.sub continuous_fst)) continuous_const))
  have hSsub : {x : E × E | gauge K x.1 = 1 ∧ gauge K x.2 = 1 ∧
      gauge K (x.2 - x.1) = 1} ⊆ K ×ˢ K := by
    rintro ⟨x, y⟩ ⟨hx, hy, -⟩
    exact ⟨hmemK x (le_of_eq hx), hmemK y (le_of_eq hy)⟩
  have hScomp : IsCompact {x : E × E | gauge K x.1 = 1 ∧ gauge K x.2 = 1 ∧
      gauge K (x.2 - x.1) = 1} := (hK.prod hK).of_isClosed_subset hScl hSsub
  have hSne : {x : E × E | gauge K x.1 = 1 ∧ gauge K x.2 = 1 ∧
      gauge K (x.2 - x.1) = 1}.Nonempty := by
    obtain ⟨p₁, h1⟩ : ∃ p₁ : E, gauge K p₁ = 1 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : E)
      have hgx := gauge_pos_of_ne K hK h0 x hx
      refine ⟨(gauge K x)⁻¹ • x, ?_⟩
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx.le), smul_eq_mul, inv_mul_cancel₀ hgx.ne']
    obtain ⟨p₂, h2, h3⟩ := exists_hexagon K hK hc h0 hsym p₁ h1
    exact ⟨(p₁, p₂), h1, h2, h3⟩
  have hf : Continuous (fun x : E × E => covol x.1 x.2) := by
    unfold covol
    exact continuous_abs.comp (by fun_prop)
  obtain ⟨⟨p₁, p₂⟩, ⟨h1, h2, h3⟩, hmin⟩ := hScomp.exists_isMinOn hSne hf.continuousOn
  exact ⟨p₁, p₂, h1, h2, h3, fun q₁ q₂ g1 g2 g3 => isMinOn_iff.mp hmin (q₁, q₂) ⟨g1, g2, g3⟩⟩

/-- The determinant of two adjacent vertices of the regular hexagon. -/
theorem covol_regular :
    covol (!₂[1, 0] : E) !₂[1 / 2, Real.sqrt 3 / 2] = Real.sqrt 3 / 2 := by
  obtain ⟨q₁, hq₁⟩ : ∃ q : E, q = !₂[1, 0] := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂⟩ : ∃ q : E, q = !₂[1 / 2, Real.sqrt 3 / 2] := ⟨_, rfl⟩
  rw [← hq₁, ← hq₂]
  have a0 : q₁ 0 = 1 := by simp [hq₁]
  have a1 : q₁ 1 = 0 := by simp [hq₁]
  have b0 : q₂ 0 = 1 / 2 := by simp [hq₂]
  have b1 : q₂ 1 = Real.sqrt 3 / 2 := by simp [hq₂]
  unfold covol
  rw [a0, a1, b0, b1, one_mul, zero_mul, sub_zero, abs_of_nonneg (by positivity)]

/-- Converse of packs_of_half_notMem: a packing lattice of a symmetric convex set has no nonzero
point whose half is an interior point. -/
theorem half_notMem_of_packs (K : Set E) (hsym : ∀ x ∈ K, -x ∈ K) (b₁ b₂ : E)
    (hP : Packs K b₁ b₂) :
    ∀ v ∈ lattice b₁ b₂, v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K := by
  intro v hv hv0 hmem
  have hd := hP v hv hv0
  have hsub : -interior K ⊆ interior K := by
    apply interior_maximal _ isOpen_interior.neg
    intro x hx
    have := hsym (-x) (interior_subset (Set.mem_neg.mp hx))
    rwa [neg_neg] at this
  have hneg : -((2 : ℝ)⁻¹ • v) ∈ interior K := hsub (Set.neg_mem_neg.mpr hmem)
  have himg : (fun z => z + v) '' interior K = interior ((fun z => z + v) '' K) :=
    (Homeomorph.addRight v).image_interior K
  have h2 : (2 : ℝ)⁻¹ • v ∈ interior ((fun z => z + v) '' K) := by
    rw [← himg]
    refine ⟨-((2 : ℝ)⁻¹ • v), hneg, ?_⟩
    change -((2 : ℝ)⁻¹ • v) + v = (2 : ℝ)⁻¹ • v
    module
  exact Set.disjoint_left.mp hd hmem h2

/-- Minkowski: for a symmetric convex set, the packing lattices are exactly the lattices with
no nonzero point whose half is an interior point. -/
theorem packs_iff_half_notMem (K : Set E) (hc : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (b₁ b₂ : E) :
    Packs K b₁ b₂ ↔ ∀ v ∈ lattice b₁ b₂, v ≠ 0 → (2 : ℝ)⁻¹ • v ∉ interior K :=
  ⟨half_notMem_of_packs K hsym b₁ b₂, packs_of_half_notMem K hc hsym b₁ b₂⟩

/-- Every inscribed affinely regular hexagon has determinant between a quarter and a third of
the area of the body. -/
theorem covol_bounds_of_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    (volume K).toReal / 4 ≤ covol p₁ p₂ ∧ 3 * covol p₁ p₂ ≤ (volume K).toReal := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  refine ⟨?_, three_covol_le_volume K hK hc h0 hsym p₁ p₂ h1 h2 h3⟩
  have hA := density_ge_of_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3
  have h4 := le_trans hA (latticePackingDensity_le_one K hK hc)
  rw [div_le_one (by positivity)] at h4
  linarith

/-- Any two inscribed affinely regular hexagons have determinants within a factor 4/3. -/
theorem covol_ratio_of_hexagons (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ q₁ q₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (g1 : gauge K q₁ = 1) (g2 : gauge K q₂ = 1) (g3 : gauge K (q₂ - q₁) = 1) :
    3 * covol p₁ p₂ ≤ 4 * covol q₁ q₂ := by
  have ha := (covol_bounds_of_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3).2
  have hb := (covol_bounds_of_hexagon K hK hc hint hsym q₁ q₂ g1 g2 g3).1
  linarith

/-- Sliding lemma, one direction: if q - s p stays outside the interior for s in [0, 1], the
boundary point a in the direction of some q - s p has a + p on the boundary as well, and the
hexagon a, a + p has determinant at most that of p, q (intermediate value theorem). -/
theorem hexagon_of_two_point_aux (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (p q : E) (hp : gauge K p = 1) (hq : gauge K q = 1) (hs : 1 ≤ gauge K (q + p))
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ gauge K (q - s • p)) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      covol p₁ p₂ ≤ covol p q := by
  have hg : Continuous (gauge K) := continuous_gauge hc h0
  have hcq : Continuous (fun s : ℝ => q - s • p) := by fun_prop
  have hΨc : Continuous (fun s : ℝ =>
      gauge K ((q - s • p) + gauge K (q - s • p) • p) - gauge K (q - s • p)) :=
    (hg.comp (hcq.add ((hg.comp hcq).smul continuous_const))).sub (hg.comp hcq)
  have hΨ0 : 0 ≤ gauge K ((q - (0 : ℝ) • p) + gauge K (q - (0 : ℝ) • p) • p) -
      gauge K (q - (0 : ℝ) • p) := by
    rw [zero_smul, sub_zero, hq, one_smul]
    linarith
  have hγ1 : 1 ≤ gauge K (q - (1 : ℝ) • p) := hφ 1 ⟨zero_le_one, le_refl _⟩
  have hΨ1 : gauge K ((q - (1 : ℝ) • p) + gauge K (q - (1 : ℝ) • p) • p) -
      gauge K (q - (1 : ℝ) • p) ≤ 0 := by
    have heq : (q - (1 : ℝ) • p) + gauge K (q - (1 : ℝ) • p) • p =
        (1 : ℝ) • q + (gauge K (q - (1 : ℝ) • p) - 1) • p := by module
    have h4 := gauge_combo_le K hc h0 q p 1 (gauge K (q - (1 : ℝ) • p) - 1) zero_le_one
      (by linarith)
    rw [← heq, hq, hp] at h4
    linarith
  have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hΨc.continuousOn
  obtain ⟨t, ht, hΨt⟩ := hivt ⟨hΨ1, hΨ0⟩
  have hγ : 1 ≤ gauge K (q - t • p) := hφ t ht
  have hγpos : 0 < gauge K (q - t • p) := by linarith
  have hΨt' : gauge K ((q - t • p) + gauge K (q - t • p) • p) = gauge K (q - t • p) := by
    have h5 : gauge K ((q - t • p) + gauge K (q - t • p) • p) - gauge K (q - t • p) = 0 := hΨt
    linarith
  refine ⟨(gauge K (q - t • p))⁻¹ • (q - t • p), (gauge K (q - t • p))⁻¹ • (q - t • p) + p,
    ?_, ?_, ?_, ?_⟩
  · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hγpos.le), smul_eq_mul, inv_mul_cancel₀ hγpos.ne']
  · have h6 : (gauge K (q - t • p))⁻¹ • (q - t • p) + p =
        (gauge K (q - t • p))⁻¹ • ((q - t • p) + gauge K (q - t • p) • p) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hγpos.ne', one_smul]
    rw [h6, gauge_smul_of_nonneg (inv_nonneg.mpr hγpos.le), smul_eq_mul, hΨt',
      inv_mul_cancel₀ hγpos.ne']
  · rw [add_sub_cancel_left]
    exact hp
  · unfold covol
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [show (gauge K (q - t • p))⁻¹ * (q 0 - t * p 0) *
        ((gauge K (q - t • p))⁻¹ * (q 1 - t * p 1) + p 1) -
        (gauge K (q - t • p))⁻¹ * (q 1 - t * p 1) *
        ((gauge K (q - t • p))⁻¹ * (q 0 - t * p 0) + p 0) =
        (gauge K (q - t • p))⁻¹ * (-(p 0 * q 1 - p 1 * q 0)) by ring, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr hγpos.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hγ)

/-- From a two-point admissible lattice to an inscribed affinely regular hexagon of no larger
determinant (one half of the Reinhardt-Mahler structure theorem). -/
theorem hexagon_of_two_point (K : Set E) (hc : Convex ℝ K) (h0 : K ∈ nhds (0 : E))
    (hsym : ∀ x ∈ K, -x ∈ K) (p q : E) (hp : gauge K p = 1) (hq : gauge K q = 1)
    (hs : 1 ≤ gauge K (p + q)) (hd : 1 ≤ gauge K (q - p)) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      covol p₁ p₂ ≤ covol p q := by
  by_cases hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ gauge K (q - s • p)
  · exact hexagon_of_two_point_aux K hc h0 p q hp hq (by rwa [add_comm]) hφ
  · have hφ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 ≤ gauge K (q - s • (-p)) := by
      intro s₂ hs₂
      by_contra hlt
      rw [not_le] at hlt
      apply hφ
      intro s₁ hs₁
      by_contra hlt₁
      rw [not_le] at hlt₁
      have heq : (s₁ + s₂) • q = s₂ • (q - s₁ • p) + s₁ • (q - s₂ • (-p)) := by module
      have h4 := gauge_combo_le K hc h0 (q - s₁ • p) (q - s₂ • (-p)) s₂ s₁ hs₂.1 hs₁.1
      rw [← heq, gauge_smul_of_nonneg (add_nonneg hs₁.1 hs₂.1), smul_eq_mul, hq, mul_one] at h4
      have hs₁pos : 0 < s₁ := by
        rcases hs₁.1.eq_or_lt with h | h
        · rw [← h, zero_smul, sub_zero, hq] at hlt₁
          exact absurd hlt₁ (lt_irrefl _)
        · exact h
      have hs₂pos : 0 < s₂ := by
        rcases hs₂.1.eq_or_lt with h | h
        · rw [← h, zero_smul, sub_zero, hq] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact h
      nlinarith [mul_lt_mul_of_pos_left hlt₁ hs₂pos, mul_lt_mul_of_pos_left hlt hs₁pos]
    have hnp : gauge K (-p) = 1 := by rw [gauge_neg hsym, hp]
    have hs' : 1 ≤ gauge K (q + -p) := by
      have h : q + -p = q - p := by abel
      rw [h]
      exact hd
    obtain ⟨p₁, p₂, g1, g2, g3, hle⟩ := hexagon_of_two_point_aux K hc h0 (-p) q hnp hq hs' hφ'
    refine ⟨p₁, p₂, g1, g2, g3, le_trans hle (le_of_eq ?_)⟩
    unfold covol
    simp only [PiLp.neg_apply]
    rw [show -p 0 * q 1 - -p 1 * q 0 = -(p 0 * q 1 - p 1 * q 0) by ring, abs_neg]

/-- Row lemma: if p lies on the boundary and no point w + k p of a lattice row is interior,
there is a two-point pair p, q of determinant at most that of p, w. Either the row line meets
the interior, and q is an endpoint of the chord between two consecutive row points, or it does
not, and q is a highest point of K in the direction of the row. -/
theorem two_point_of_row (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (p w : E) (hcov : covol p w ≠ 0)
    (hrow : ∀ k : ℤ, 1 ≤ gauge K (w + (k : ℝ) • p)) :
    ∃ q : E, gauge K q = 1 ∧ 1 ≤ gauge K (p + q) ∧ 1 ≤ gauge K (q - p) ∧
      covol p q ≤ covol p w := by
  by_cases ha : ∀ s : ℝ, 1 ≤ gauge K (w + s • p)
  · have hD : cr p w ≠ 0 := cr_ne_zero_of_covol p w hcov
    have hmemK : ∀ z : E, gauge K z ≤ 1 → z ∈ K := fun z hz => by
      rw [← hK.isClosed.closure_eq]
      exact (gauge_le_one_iff_mem_closure hc h0).mp hz
    have hfc : Continuous (fun y : E => cr p y * cr p w) := by
      unfold cr
      fun_prop
    obtain ⟨q, hqK, hmax⟩ := hK.exists_isMaxOn ⟨0, mem_of_mem_nhds h0⟩ hfc.continuousOn
    have hmax' : ∀ y ∈ K, cr p y * cr p w ≤ cr p q * cr p w :=
      fun y hy => isMaxOn_iff.mp hmax y hy
    have hcr_smul : ∀ (c : ℝ) (z : E), cr p (c • z) = c * cr p z := by
      intro c z
      unfold cr
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    have hadd : ∀ z₁ z₂ : E, cr p (z₁ + z₂) = cr p z₁ + cr p z₂ := by
      intro z₁ z₂
      unfold cr
      simp only [PiLp.add_apply]
      ring
    have hsub : ∀ z₁ z₂ : E, cr p (z₁ - z₂) = cr p z₁ - cr p z₂ := by
      intro z₁ z₂
      unfold cr
      simp only [PiLp.sub_apply]
      ring
    have hcrp : cr p p = 0 := by
      unfold cr
      ring
    have hgw : 1 ≤ gauge K w := by
      have h := ha 0
      rwa [zero_smul, add_zero] at h
    have hMpos : 0 < cr p q * cr p w := by
      have hy0 : (gauge K w)⁻¹ • w ∈ K := by
        apply hmemK
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr (by linarith)), smul_eq_mul,
          inv_mul_cancel₀ (by linarith)]
      have h5 := hmax' _ hy0
      rw [hcr_smul] at h5
      have h6 : 0 < cr p w * cr p w := mul_self_pos.mpr hD
      have hi : 0 < (gauge K w)⁻¹ := inv_pos.mpr (by linarith)
      nlinarith [mul_pos hi h6]
    have hkey : ∀ z : E, cr p z * cr p w = cr p q * cr p w → 1 ≤ gauge K z := by
      intro z hz
      by_contra hlt
      rw [not_le] at hlt
      have hz0 : z ≠ 0 := by
        rintro rfl
        have h7 : cr p (0 : E) = 0 := by
          unfold cr
          simp
        rw [h7, zero_mul] at hz
        linarith
      have hgz : 0 < gauge K z := gauge_pos_of_ne K hK h0 z hz0
      have hy : (gauge K z)⁻¹ • z ∈ K := by
        apply hmemK
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgz.le), smul_eq_mul, inv_mul_cancel₀ hgz.ne']
      have h5 := hmax' _ hy
      rw [hcr_smul, mul_assoc, hz] at h5
      have hinv : 1 < (gauge K z)⁻¹ := (one_lt_inv₀ hgz).mpr hlt
      nlinarith
    have hq1 : gauge K q = 1 := le_antisymm (gauge_le_one_of_mem hqK) (hkey q rfl)
    refine ⟨q, hq1, hkey _ (by rw [hadd, hcrp, zero_add]),
      hkey _ (by rw [hsub, hcrp, sub_zero]), ?_⟩
    rw [covol_eq_abs_cr, covol_eq_abs_cr]
    by_contra hgt
    rw [not_le] at hgt
    have hM : cr p w * cr p w < cr p q * cr p w := by
      have h1 : |cr p w| * |cr p w| < |cr p q| * |cr p w| :=
        mul_lt_mul_of_pos_right hgt (abs_pos.mpr hD)
      rw [← abs_mul, ← abs_mul, abs_mul_self, abs_of_pos hMpos] at h1
      exact h1
    have hq0 : cr p q ≠ 0 := by
      intro h
      rw [h, zero_mul] at hMpos
      exact lt_irrefl _ hMpos
    have hratio : (cr p w * cr p w) / (cr p q * cr p w) < 1 := (div_lt_one hMpos).mpr hM
    have hrpos : 0 ≤ (cr p w * cr p w) / (cr p q * cr p w) :=
      div_nonneg (mul_self_nonneg _) hMpos.le
    have hcx : cr p (((cr p w * cr p w) / (cr p q * cr p w)) • q) = cr p w := by
      rw [hcr_smul, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hq0 hD)]
      ring
    have hxw : cr p (((cr p w * cr p w) / (cr p q * cr p w)) • q - w) = 0 := by
      rw [hsub, hcx, sub_self]
    have hexp := co_expand p w (((cr p w * cr p w) / (cr p q * cr p w)) • q - w) hD
    have hcoB : coB p w (((cr p w * cr p w) / (cr p q * cr p w)) • q - w) = 0 := by
      unfold coB
      rw [hxw, zero_div]
    rw [hcoB, zero_smul, add_zero] at hexp
    have hgx := ha (coA p w (((cr p w * cr p w) / (cr p q * cr p w)) • q - w))
    rw [← hexp, add_sub_cancel, gauge_smul_of_nonneg hrpos, hq1, smul_eq_mul, mul_one] at hgx
    linarith
  · have hb : ∃ s₀ : ℝ, gauge K (w + s₀ • p) < 1 := by
      by_contra h
      apply ha
      intro s
      by_contra h'
      exact h ⟨s, not_le.mp h'⟩
    obtain ⟨s₀, hs₀⟩ := hb
    have hg : Continuous (gauge K) := continuous_gauge hc h0
    have hφc : Continuous (fun s : ℝ => gauge K (w + s • p)) := hg.comp (by fun_prop)
    have hk := hrow ⌊s₀⌋
    have hk1 := hrow (⌊s₀⌋ + 1)
    have hfl : (⌊s₀⌋ : ℝ) ≤ s₀ := Int.floor_le s₀
    have hfl1 : s₀ < (⌊s₀⌋ : ℝ) + 1 := Int.lt_floor_add_one s₀
    have hivt := intermediate_value_Icc' hfl hφc.continuousOn
    obtain ⟨sL, hsL, hφL⟩ := hivt ⟨hs₀.le, hk⟩
    have hφL' : gauge K (w + sL • p) = 1 := hφL
    refine ⟨w + sL • p, hφL', ?_, ?_, ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      have heq : (sL + 1 - s₀) • (w + ((⌊s₀⌋ + 1 : ℤ) : ℝ) • p) =
          (sL - ⌊s₀⌋) • (w + s₀ • p) + ((⌊s₀⌋ : ℝ) + 1 - s₀) • (p + (w + sL • p)) := by
        push_cast
        module
      have h4 := gauge_combo_le K hc h0 (w + s₀ • p) (p + (w + sL • p)) (sL - ⌊s₀⌋)
        ((⌊s₀⌋ : ℝ) + 1 - s₀) (by linarith [hsL.1]) (by linarith)
      rw [← heq, gauge_smul_of_nonneg (by linarith [hsL.1]), smul_eq_mul] at h4
      have e1 := mul_le_mul_of_nonneg_left hk1 (by linarith [hsL.1] : (0 : ℝ) ≤ sL + 1 - s₀)
      have e2 := mul_le_mul_of_nonneg_left hs₀.le (by linarith [hsL.1] : (0 : ℝ) ≤ sL - ⌊s₀⌋)
      have e3 := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < (⌊s₀⌋ : ℝ) + 1 - s₀)
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have heq : (s₀ - sL + 1) • (w + sL • p) =
          (s₀ - sL) • ((w + sL • p) - p) + (1 : ℝ) • (w + s₀ • p) := by
        module
      have h4 := gauge_combo_le K hc h0 ((w + sL • p) - p) (w + s₀ • p) (s₀ - sL) 1
        (by linarith [hsL.2]) zero_le_one
      rw [← heq, gauge_smul_of_nonneg (by linarith [hsL.2]), smul_eq_mul, hφL'] at h4
      have e2 := mul_le_mul_of_nonneg_left hlt.le (by linarith [hsL.2] : (0 : ℝ) ≤ s₀ - sL)
      linarith
    · apply le_of_eq
      unfold covol
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      congr 1
      ring

/-- A boundary point p and one admissible lattice row give an inscribed affinely regular
hexagon of determinant at most that of p and the row vector. -/
theorem hexagon_of_row (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (hsym : ∀ x ∈ K, -x ∈ K) (p w : E) (hp : gauge K p = 1)
    (hcov : covol p w ≠ 0) (hrow : ∀ k : ℤ, 1 ≤ gauge K (w + (k : ℝ) • p)) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      covol p₁ p₂ ≤ covol p w := by
  obtain ⟨q, hq, hs, hd, hle⟩ := two_point_of_row K hK hc h0 p w hcov hrow
  obtain ⟨p₁, p₂, g1, g2, g3, hle'⟩ := hexagon_of_two_point K hc h0 hsym p q hp hq hs hd
  exact ⟨p₁, p₂, g1, g2, g3, le_trans hle' hle⟩

/-- Bilinearity of the cross product on combinations of two vectors. -/
theorem cr_combo (u v : E) (a b c e : ℝ) :
    cr (a • u + b • v) (c • u + e • v) = (a * e - b * c) * cr u v := by
  unfold cr
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coA_smul' (u v : E) (c : ℝ) (x : E) : coA u v (c • x) = c * coA u v x := by
  unfold coA cr
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem coB_smul' (u v : E) (c : ℝ) (x : E) : coB u v (c • x) = c * coB u v x := by
  unfold coB cr
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Reinhardt-Mahler structure theorem (the hard half): every admissible lattice, that is a
lattice with no nonzero point of gauge less than one, has an inscribed affinely regular hexagon
of no larger determinant. Proof: a lattice point of smallest gauge, scaled to the boundary,
Bezout for a row vector, the row lemma and the sliding lemma. -/
theorem hexagon_of_admissible (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : K ∈ nhds (0 : E)) (hsym : ∀ x ∈ K, -x ∈ K) (u₁ u₂ : E) (hcov : covol u₁ u₂ ≠ 0)
    (hadm : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → 1 ≤ gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂)) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      covol p₁ p₂ ≤ covol u₁ u₂ := by
  have hD : cr u₁ u₂ ≠ 0 := cr_ne_zero_of_covol u₁ u₂ hcov
  have hmemK : ∀ z : E, gauge K z ≤ 1 → z ∈ K := fun z hz => by
    rw [← hK.isClosed.closure_eq]
    exact (gauge_le_one_iff_mem_closure hc h0).mp hz
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (continuous_coA u₁ u₂).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (continuous_coB u₁ u₂).continuousOn
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ → ℝ, ∀ m n, f m n = gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂) :=
    ⟨fun m n => gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂), fun _ _ => rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₁ C₂ := ⟨_, rfl⟩
  have hbound : ∀ m n : ℤ, |(m : ℝ)| ≤ C * f m n ∧ |(n : ℝ)| ≤ C * f m n := by
    intro m n
    rw [hf]
    by_cases hx : (m : ℝ) • u₁ + (n : ℝ) • u₂ = 0
    · obtain ⟨hm, hn⟩ := eq_zero_of_combo u₁ u₂ hcov _ _ hx
      rw [hx, gauge_zero, mul_zero, hm, hn, abs_zero]
      exact ⟨le_refl _, le_refl _⟩
    · have hgx : 0 < gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂) := gauge_pos_of_ne K hK h0 _ hx
      have hy : (gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂))⁻¹ • ((m : ℝ) • u₁ + (n : ℝ) • u₂) ∈ K := by
        apply hmemK
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgx.le), smul_eq_mul, inv_mul_cancel₀ hgx.ne']
      have b1 := hC₁ _ hy
      have b2 := hC₂ _ hy
      rw [coA_smul', coA_combo u₁ u₂ hD, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hgx), inv_mul_le_iff₀ hgx] at b1
      rw [coB_smul', coB_combo u₁ u₂ hD, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hgx), inv_mul_le_iff₀ hgx] at b2
      have hm1 : C₁ ≤ C := by rw [hCdef]; exact le_max_left _ _
      have hm2 : C₂ ≤ C := by rw [hCdef]; exact le_max_right _ _
      have e1 := mul_le_mul_of_nonneg_left hm1 hgx.le
      have e2 := mul_le_mul_of_nonneg_left hm2 hgx.le
      constructor
      · linarith
      · linarith
  have hadm' : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → 1 ≤ f m n := fun m n h => by
    rw [hf]
    exact hadm m n h
  have hCR : 1 ≤ C * f 1 0 := by
    have h := (hbound 1 0).1
    rwa [Int.cast_one, abs_one] at h
  have hR : 1 ≤ f 1 0 := hadm' 1 0 (Or.inl one_ne_zero)
  have hCpos : 0 < C := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * f 1 0 ≤ N := ⟨⌈C * f 1 0⌉₊, Nat.le_ceil _⟩
  have hN1 : (1 : ℤ) ≤ N := by
    have h : (1 : ℝ) ≤ N := le_trans hCR hN
    exact_mod_cast h
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
      (fun mn : ℤ × ℤ => mn ≠ (0, 0)) := by
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, hN1⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    intro h
    rw [Prod.mk.injEq] at h
    exact one_ne_zero h.1
  obtain ⟨⟨m₀, n₀⟩, hmem, hmin⟩ := Finset.exists_min_image _ (fun mn : ℤ × ℤ => f mn.1 mn.2)
    ⟨_, h10⟩
  have hmn₀ : m₀ ≠ 0 ∨ n₀ ≠ 0 := by
    rw [Finset.mem_filter] at hmem
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact hmem.2 (by rw [h.1, h.2])
  have hminall : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f m₀ n₀ ≤ f m n := by
    intro m n hmn
    by_cases hin : (m, n) ∈ ((Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc (-(N : ℤ)) N)).filter
        (fun mn : ℤ × ℤ => mn ≠ (0, 0))
    · exact hmin (m, n) hin
    · have h1 : f m₀ n₀ ≤ f 1 0 := hmin (1, 0) h10
      have hout : (N : ℝ) < |(m : ℝ)| ∨ (N : ℝ) < |(n : ℝ)| := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        apply hin
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hm' : |m| ≤ (N : ℤ) := by exact_mod_cast hcon.1
        have hn' : |n| ≤ (N : ℤ) := by exact_mod_cast hcon.2
        refine ⟨⟨abs_le.mp hm', abs_le.mp hn'⟩, ?_⟩
        intro heq
        rw [Prod.mk.injEq] at heq
        rcases hmn with h | h
        · exact h heq.1
        · exact h heq.2
      have hb := hbound m n
      rcases hout with h | h
      · have h2 : C * f 1 0 < C * f m n := by linarith [hb.1]
        have h3 := lt_of_mul_lt_mul_left h2 hCpos.le
        linarith
      · have h2 : C * f 1 0 < C * f m n := by linarith [hb.2]
        have h3 := lt_of_mul_lt_mul_left h2 hCpos.le
        linarith
  have hμ1 : 1 ≤ f m₀ n₀ := hadm' m₀ n₀ hmn₀
  have hμpos : 0 < f m₀ n₀ := by linarith
  have hgcd : Int.gcd m₀ n₀ = 1 := by
    obtain ⟨m', hm'⟩ : (Int.gcd m₀ n₀ : ℤ) ∣ m₀ := Int.gcd_dvd_left ..
    obtain ⟨n', hn'⟩ : (Int.gcd m₀ n₀ : ℤ) ∣ n₀ := Int.gcd_dvd_right ..
    have hd0 : Int.gcd m₀ n₀ ≠ 0 := by
      intro h
      rw [Int.gcd_eq_zero_iff] at h
      rcases hmn₀ with h' | h'
      · exact h' h.1
      · exact h' h.2
    have hmn' : m' ≠ 0 ∨ n' ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      rcases hmn₀ with h' | h'
      · apply h'
        rw [hm', h.1, mul_zero]
      · apply h'
        rw [hn', h.2, mul_zero]
    have h1 := hminall m' n' hmn'
    have h2 : f m₀ n₀ = (Int.gcd m₀ n₀ : ℝ) * f m' n' := by
      rw [hf, hf]
      have e1 : (m₀ : ℝ) = ((Int.gcd m₀ n₀ : ℕ) : ℝ) * m' := by exact_mod_cast hm'
      have e2 : (n₀ : ℝ) = ((Int.gcd m₀ n₀ : ℕ) : ℝ) * n' := by exact_mod_cast hn'
      have e3 : (m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂ =
          ((Int.gcd m₀ n₀ : ℕ) : ℝ) • ((m' : ℝ) • u₁ + (n' : ℝ) • u₂) := by
        rw [e1, e2]
        module
      rw [e3, gauge_smul_of_nonneg (Nat.cast_nonneg _), smul_eq_mul]
    have hd1 : (1 : ℝ) ≤ (Int.gcd m₀ n₀ : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
    have hle : (Int.gcd m₀ n₀ : ℝ) ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (Int.gcd m₀ n₀ : ℝ)),
        mul_pos (sub_pos.mpr hgt) hμpos]
    have h3 : (Int.gcd m₀ n₀ : ℝ) = 1 := le_antisymm hle hd1
    exact_mod_cast h3
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, m₀ * a + n₀ * b = 1 := by
    refine ⟨Int.gcdA m₀ n₀, Int.gcdB m₀ n₀, ?_⟩
    have h := Int.gcd_eq_gcd_ab m₀ n₀
    rw [hgcd] at h
    exact_mod_cast h.symm
  have habR : (m₀ : ℝ) * a + n₀ * b = 1 := by exact_mod_cast hab
  have hpg : gauge K ((f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂)) = 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hμpos.le), smul_eq_mul, ← hf,
      inv_mul_cancel₀ hμpos.ne']
  have hrow : ∀ k : ℤ, 1 ≤ gauge K ((f m₀ n₀)⁻¹ • (((-b : ℤ) : ℝ) • u₁ + (a : ℝ) • u₂) +
      (k : ℝ) • ((f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂))) := by
    intro k
    have heq : (f m₀ n₀)⁻¹ • (((-b : ℤ) : ℝ) • u₁ + (a : ℝ) • u₂) +
        (k : ℝ) • ((f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂)) =
        (f m₀ n₀)⁻¹ • (((-b + k * m₀ : ℤ) : ℝ) • u₁ + ((a + k * n₀ : ℤ) : ℝ) • u₂) := by
      push_cast
      module
    have hne : (-b + k * m₀ ≠ 0) ∨ (a + k * n₀ ≠ 0) := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      have h5 : m₀ * (a + k * n₀) - n₀ * (-b + k * m₀) = 1 := by linear_combination hab
      rw [h.1, h.2] at h5
      simp at h5
    have hge := hminall _ _ hne
    rw [heq, gauge_smul_of_nonneg (inv_nonneg.mpr hμpos.le), smul_eq_mul, ← hf,
      ← div_eq_inv_mul, le_div_iff₀ hμpos, one_mul]
    exact hge
  have hcovpw : covol ((f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂))
      ((f m₀ n₀)⁻¹ • (((-b : ℤ) : ℝ) • u₁ + (a : ℝ) • u₂)) =
      (f m₀ n₀)⁻¹ * (f m₀ n₀)⁻¹ * covol u₁ u₂ := by
    rw [covol_eq_abs_cr, covol_eq_abs_cr]
    have e1 : (f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂) =
        ((f m₀ n₀)⁻¹ * m₀) • u₁ + ((f m₀ n₀)⁻¹ * n₀) • u₂ := by module
    have e2 : (f m₀ n₀)⁻¹ • (((-b : ℤ) : ℝ) • u₁ + (a : ℝ) • u₂) =
        ((f m₀ n₀)⁻¹ * ((-b : ℤ) : ℝ)) • u₁ + ((f m₀ n₀)⁻¹ * a) • u₂ := by module
    rw [e1, e2, cr_combo]
    have e3 : (f m₀ n₀)⁻¹ * (m₀ : ℝ) * ((f m₀ n₀)⁻¹ * (a : ℝ)) -
        (f m₀ n₀)⁻¹ * (n₀ : ℝ) * ((f m₀ n₀)⁻¹ * ((-b : ℤ) : ℝ)) =
        (f m₀ n₀)⁻¹ * (f m₀ n₀)⁻¹ := by
      push_cast
      linear_combination ((f m₀ n₀)⁻¹ * (f m₀ n₀)⁻¹) * habR
    rw [e3, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hμpos.le)
      (inv_nonneg.mpr hμpos.le))]
  have hcov' : covol ((f m₀ n₀)⁻¹ • ((m₀ : ℝ) • u₁ + (n₀ : ℝ) • u₂))
      ((f m₀ n₀)⁻¹ • (((-b : ℤ) : ℝ) • u₁ + (a : ℝ) • u₂)) ≠ 0 := by
    rw [hcovpw]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hμpos.ne') (inv_ne_zero hμpos.ne')) hcov
  obtain ⟨p₁, p₂, g1, g2, g3, hle⟩ := hexagon_of_row K hK hc h0 hsym _ _ hpg hcov' hrow
  refine ⟨p₁, p₂, g1, g2, g3, le_trans hle ?_⟩
  rw [hcovpw]
  have hinv : (f m₀ n₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1
  have hinv0 : 0 ≤ (f m₀ n₀)⁻¹ := inv_nonneg.mpr hμpos.le
  have hD0 : 0 ≤ covol u₁ u₂ := abs_nonneg _
  exact mul_le_of_le_one_left hD0 (mul_le_one₀ hinv hinv0 hinv)

/-- Structure theorem for packing lattices: every packing lattice of K has an inscribed
affinely regular hexagon with four times its determinant at most the covolume of the lattice. -/
theorem hexagon_of_packs (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (b₁ b₂ : E)
    (hcov : covol b₁ b₂ ≠ 0) (hP : Packs K b₁ b₂) :
    ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
      4 * covol p₁ p₂ ≤ covol b₁ b₂ := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hhalf := half_notMem_of_packs K hsym b₁ b₂ hP
  have hcovu : covol ((2 : ℝ)⁻¹ • b₁) ((2 : ℝ)⁻¹ • b₂) = covol b₁ b₂ / 4 := by
    unfold covol
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (2 : ℝ)⁻¹ * b₁ 0 * ((2 : ℝ)⁻¹ * b₂ 1) - (2 : ℝ)⁻¹ * b₁ 1 * ((2 : ℝ)⁻¹ * b₂ 0) =
      (1 / 4) * (b₁ 0 * b₂ 1 - b₁ 1 * b₂ 0) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  have hadm : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
      1 ≤ gauge K ((m : ℝ) • ((2 : ℝ)⁻¹ • b₁) + (n : ℝ) • ((2 : ℝ)⁻¹ • b₂)) := by
    intro m n hmn
    by_contra hlt
    rw [not_le] at hlt
    have hv : (m : ℝ) • b₁ + (n : ℝ) • b₂ ∈ lattice b₁ b₂ := ⟨m, n, rfl⟩
    have hv0 : (m : ℝ) • b₁ + (n : ℝ) • b₂ ≠ 0 := by
      intro h
      obtain ⟨hm, hn⟩ := eq_zero_of_combo b₁ b₂ hcov _ _ h
      rcases hmn with h' | h'
      · exact h' (by exact_mod_cast hm)
      · exact h' (by exact_mod_cast hn)
    apply hhalf _ hv hv0
    rw [← gauge_lt_one_iff_mem_interior hc h0]
    have heq : (2 : ℝ)⁻¹ • ((m : ℝ) • b₁ + (n : ℝ) • b₂) =
        (m : ℝ) • ((2 : ℝ)⁻¹ • b₁) + (n : ℝ) • ((2 : ℝ)⁻¹ • b₂) := by module
    rw [heq]
    exact hlt
  have hcovu' : covol ((2 : ℝ)⁻¹ • b₁) ((2 : ℝ)⁻¹ • b₂) ≠ 0 := by
    rw [hcovu]
    exact div_ne_zero hcov (by norm_num)
  obtain ⟨p₁, p₂, g1, g2, g3, hle⟩ := hexagon_of_admissible K hK hc h0 hsym _ _ hcovu' hadm
  refine ⟨p₁, p₂, g1, g2, g3, ?_⟩
  rw [hcovu] at hle
  linarith

/-- Upper bound for the density from a lower bound on all inscribed hexagons. -/
theorem density_le_of_hexagon_lower (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (d : ℝ) (hd : 0 < d)
    (hmin : ∀ p₁ p₂ : E, gauge K p₁ = 1 → gauge K p₂ = 1 → gauge K (p₂ - p₁) = 1 →
      d ≤ covol p₁ p₂) :
    latticePackingDensity K ≤ (volume K).toReal / (4 * d) := by
  unfold latticePackingDensity
  apply Real.sSup_le
  · rintro δ ⟨b₁, b₂, hcov, hP, rfl⟩
    obtain ⟨p₁, p₂, g1, g2, g3, hle⟩ := hexagon_of_packs K hK hc hint hsym b₁ b₂ hcov hP
    have h4 := hmin p₁ p₂ g1 g2 g3
    exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg (by positivity) (by linarith)
  · positivity

/-- Reinhardt's formula: the lattice packing density of a symmetric convex body is its area
divided by four times the determinant of a smallest inscribed affinely regular hexagon. -/
theorem density_eq_of_min_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      covol p₁ p₂ ≤ covol q₁ q₂) :
    latticePackingDensity K = (volume K).toReal / (4 * covol p₁ p₂) := by
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  exact le_antisymm (density_le_of_hexagon_lower K hK hc hint hsym _ hd hmin)
    (density_ge_of_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3)

/-- The conjectured inequality for a body is equivalent to the existence of a small inscribed
affinely regular hexagon (so the hexagon form loses nothing). -/
theorem reinhardt_iff_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    smoothedOctagonDensity ≤ latticePackingDensity K ↔
      ∃ p₁ p₂ : E, gauge K p₁ = 1 ∧ gauge K p₂ = 1 ∧ gauge K (p₂ - p₁) = 1 ∧
        smoothedOctagonDensity ≤ (volume K).toReal / (4 * covol p₁ p₂) := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  constructor
  · intro h
    obtain ⟨p₁, p₂, h1, h2, h3, hmin⟩ := exists_min_hexagon K hK hc h0 hsym
    refine ⟨p₁, p₂, h1, h2, h3, ?_⟩
    rw [← density_eq_of_min_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3 hmin]
    exact h
  · rintro ⟨p₁, p₂, h1, h2, h3, h⟩
    exact h.trans (density_ge_of_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3)

/-- Proved area bounds for a body with the regular hexagon inscribed: between 3 sqrt 3 / 2 (the
hexagon itself, about 2.598) and 2 sqrt 3 (density at most one, about 3.464). The open core asks
for 2 sqrt 3 c (about 3.126) when the regular hexagon is a smallest inscribed one. -/
theorem area_bounds_of_regular_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hn1 : gauge K (!₂[1, 0] : E) = 1)
    (hn2 : gauge K (!₂[1 / 2, Real.sqrt 3 / 2] : E) = 1)
    (hn3 : gauge K ((!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0]) = 1) :
    3 * (Real.sqrt 3 / 2) ≤ (volume K).toReal ∧ (volume K).toReal ≤ 2 * Real.sqrt 3 := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · have h := three_covol_le_volume K hK hc h0 hsym _ _ hn1 hn2 hn3
    rwa [covol_regular] at h
  · have hA := density_ge_of_hexagon K hK hc hint hsym _ _ hn1 hn2 hn3
    have h1 := latticePackingDensity_le_one K hK hc
    rw [covol_regular] at hA
    have h2 := le_trans hA h1
    rw [div_le_one (by positivity)] at h2
    linarith

/-- The conjectured inequality for a body in terms of a smallest inscribed affinely regular
hexagon: area at least 4 c times its determinant. -/
theorem reinhardt_iff_min_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      covol p₁ p₂ ≤ covol q₁ q₂) :
    smoothedOctagonDensity ≤ latticePackingDensity K ↔
      4 * smoothedOctagonDensity * covol p₁ p₂ ≤ (volume K).toReal := by
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  rw [density_eq_of_min_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3 hmin,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Every symmetric convex body has a smallest inscribed affinely regular hexagon, and its
lattice packing density is the area divided by four times the determinant of that hexagon. -/
theorem exists_density_formula (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ p₁ p₂ : E, p₁ ∈ frontier K ∧ p₂ ∈ frontier K ∧ p₂ - p₁ ∈ frontier K ∧
      covol p₁ p₂ ≠ 0 ∧ latticePackingDensity K = (volume K).toReal / (4 * covol p₁ p₂) := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  obtain ⟨p₁, p₂, h1, h2, h3, hmin⟩ := exists_min_hexagon K hK hc h0 hsym
  exact ⟨p₁, p₂, (gauge_eq_one_iff_mem_frontier hc h0).mp h1,
    (gauge_eq_one_iff_mem_frontier hc h0).mp h2, (gauge_eq_one_iff_mem_frontier hc h0).mp h3,
    covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3,
    density_eq_of_min_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3 hmin⟩

/-- A densest lattice packing exists: the supremum defining the lattice packing density is
attained, by the lattice of a smallest inscribed affinely regular hexagon. -/
theorem exists_optimal_lattice (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ b₁ b₂ : E, covol b₁ b₂ ≠ 0 ∧ Packs K b₁ b₂ ∧
      latticePackingDensity K = (volume K).toReal / covol b₁ b₂ := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  obtain ⟨p₁, p₂, h1, h2, h3, hmin⟩ := exists_min_hexagon K hK hc h0 hsym
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  refine ⟨(2 : ℝ) • p₁, (2 : ℝ) • p₂, ?_, ?_, ?_⟩
  · rw [covol_two_smul]
    exact mul_ne_zero (by norm_num) hcov
  · exact packs_of_half_notMem K hc hsym _ _ (hexagon_admissible K hc h0 hsym p₁ p₂ h1 h2 h3)
  · rw [covol_two_smul]
    exact density_eq_of_min_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3 hmin

/-- Mahler's bound in extremal form: if the regular hexagon is a smallest inscribed affinely
regular hexagon of K, the area of K is at least 3 (the open core asks for 2 sqrt 3 c, about
3.126). -/
theorem area_ge_three_of_min_regular (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      Real.sqrt 3 / 2 ≤ covol q₁ q₂) :
    3 ≤ (volume K).toReal := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle := density_le_of_hexagon_lower K hK hc hint hsym (Real.sqrt 3 / 2) (by positivity)
    hmin
  have hM := sqrt_three_div_two_le_density K hK hc hint hsym
  have h := le_trans hM hle
  rw [le_div_iff₀ (by positivity)] at h
  have h3 : Real.sqrt 3 / 2 * (4 * (Real.sqrt 3 / 2)) = 3 := by
    rw [show Real.sqrt 3 / 2 * (4 * (Real.sqrt 3 / 2)) = Real.sqrt 3 ^ 2 by ring, hs3]
  linarith

/-- For a body whose smallest inscribed affinely regular hexagon is the regular one, the
conjectured inequality is equivalent to the area bound asked by the open core. -/
theorem reinhardt_iff_area_of_min_regular (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hn1 : gauge K (!₂[1, 0] : E) = 1)
    (hn2 : gauge K (!₂[1 / 2, Real.sqrt 3 / 2] : E) = 1)
    (hn3 : gauge K ((!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0]) = 1)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      Real.sqrt 3 / 2 ≤ covol q₁ q₂) :
    smoothedOctagonDensity ≤ latticePackingDensity K ↔
      2 * Real.sqrt 3 * smoothedOctagonDensity ≤ (volume K).toReal := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmin' : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      covol (!₂[1, 0] : E) !₂[1 / 2, Real.sqrt 3 / 2] ≤ covol q₁ q₂ := by
    intro q₁ q₂ g1 g2 g3
    rw [covol_regular]
    exact hmin q₁ q₂ g1 g2 g3
  rw [density_eq_of_min_hexagon K hK hc hint hsym _ _ hn1 hn2 hn3 hmin', covol_regular,
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The conjecture for normalized centrally symmetric convex polygons whose smallest inscribed
affinely regular hexagon is the regular one, from the open core. -/
theorem density_of_norm_poly (F : Set E) (hF : F.Finite) (hFsym : ∀ x ∈ F, -x ∈ F)
    (hint : (interior (convexHull ℝ F)).Nonempty)
    (hn1 : (!₂[1, 0] : E) ∈ frontier (convexHull ℝ F))
    (hn2 : (!₂[1 / 2, Real.sqrt 3 / 2] : E) ∈ frontier (convexHull ℝ F))
    (hn3 : (!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0] ∈ frontier (convexHull ℝ F))
    (hmin : ∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) → Real.sqrt 3 / 2 ≤ covol p₁ p₂) :
    smoothedOctagonDensity ≤ latticePackingDensity (convexHull ℝ F) := by
  have hK : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hc : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hsub : convexHull ℝ F ⊆ -convexHull ℝ F :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ F (hFsym x hx)))
      (convex_convexHull ℝ F).neg
  have hsym : ∀ x ∈ convexHull ℝ F, -x ∈ convexHull ℝ F := fun x hx => Set.mem_neg.mp (hsub hx)
  have h0 : convexHull ℝ F ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior _ hc hint hsym)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hA := density_ge_of_hexagon _ hK hc hint hsym _ _
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn1)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn2)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn3)
  rw [covol_regular] at hA
  have hVpos : 0 < (volume (convexHull ℝ F)).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hint).ne'
      hK.measure_lt_top.ne
  by_cases hex : ∃ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) ∧
      p₂ ∈ frontier (convexHull ℝ F) ∧ p₂ - p₁ ∈ frontier (convexHull ℝ F) ∧
      smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal ≤ 3 * covol p₁ p₂
  · obtain ⟨p₁, p₂, f1, f2, f3, hle⟩ := hex
    have hB := density_ge_three_covol_div_vol _ hK hc hint hsym p₁ p₂
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f1)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f2)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f3)
    refine le_trans ?_ hB
    rw [le_div_iff₀ hVpos]
    exact hle
  · have hmax : ∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) →
        p₂ ∈ frontier (convexHull ℝ F) → p₂ - p₁ ∈ frontier (convexHull ℝ F) →
        3 * covol p₁ p₂ < smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal := by
      intro p₁ p₂ f1 f2 f3
      by_contra hn
      exact hex ⟨p₁, p₂, f1, f2, f3, not_lt.mp hn⟩
    have hV := core_min F hF hFsym hint hn1 hn2 hn3 hmin hmax
    refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- The conjecture for centrally symmetric convex polygons: a linear change of coordinates
makes a smallest inscribed affinely regular hexagon regular. -/
theorem density_of_poly (F : Set E) (hF : F.Finite) (hFsym : ∀ x ∈ F, -x ∈ F)
    (hint : (interior (convexHull ℝ F)).Nonempty) :
    smoothedOctagonDensity ≤ latticePackingDensity (convexHull ℝ F) := by
  have hK : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hc : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hsub : convexHull ℝ F ⊆ -convexHull ℝ F :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ F (hFsym x hx)))
      (convex_convexHull ℝ F).neg
  have hsym : ∀ x ∈ convexHull ℝ F, -x ∈ convexHull ℝ F := fun x hx => Set.mem_neg.mp (hsub hx)
  have h0 : convexHull ℝ F ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior _ hc hint hsym)
  obtain ⟨p₁, p₂, h1, h2, h3, hminK⟩ := exists_min_hexagon _ hK hc h0 hsym
  have hcov := covol_ne_zero_of_hexagon _ hsym p₁ p₂ h1 h2 h3
  obtain ⟨L, hL1, hL2⟩ := exists_normalizing_map p₁ p₂ hcov
  have himg : L '' convexHull ℝ F = convexHull ℝ (L '' F) :=
    (L : E →ₗ[ℝ] E).image_convexHull F
  have hfr0 : frontier (L '' convexHull ℝ F) = L '' frontier (convexHull ℝ F) :=
    (L.toHomeomorph.image_frontier _).symm
  have hfr : ∀ x : E, x ∈ frontier (convexHull ℝ F) →
      L x ∈ frontier (convexHull ℝ (L '' F)) := by
    intro x hx
    rw [← himg, hfr0]
    exact ⟨x, hx, rfl⟩
  have f1 := hfr p₁ ((gauge_eq_one_iff_mem_frontier hc h0).mp h1)
  have f2 := hfr p₂ ((gauge_eq_one_iff_mem_frontier hc h0).mp h2)
  have f3 := hfr (p₂ - p₁) ((gauge_eq_one_iff_mem_frontier hc h0).mp h3)
  rw [hL1] at f1
  rw [hL2] at f2
  rw [map_sub, hL1, hL2] at f3
  have hF' : (L '' F).Finite := hF.image _
  have hFsym' : ∀ x ∈ L '' F, -x ∈ L '' F := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hFsym x hx, map_neg L x⟩
  have hint' : (interior (convexHull ℝ (L '' F))).Nonempty := by
    rw [← himg]
    have h5 : interior (L '' convexHull ℝ F) = L '' interior (convexHull ℝ F) :=
      (L.toHomeomorph.image_interior _).symm
    rw [h5]
    exact hint.image _
  have h6 : covol (L p₁) (L p₂) = Real.sqrt 3 / 2 := by
    rw [hL1, hL2]
    exact covol_regular
  have hmin' : ∀ r₁ r₂ : E, r₁ ∈ frontier (convexHull ℝ (L '' F)) →
      r₂ ∈ frontier (convexHull ℝ (L '' F)) → r₂ - r₁ ∈ frontier (convexHull ℝ (L '' F)) →
      Real.sqrt 3 / 2 ≤ covol r₁ r₂ := by
    intro r₁ r₂ hr1 hr2 hr3
    rw [← himg, hfr0] at hr1 hr2 hr3
    obtain ⟨x₁, hx₁, rfl⟩ := hr1
    obtain ⟨x₂, hx₂, rfl⟩ := hr2
    obtain ⟨x₃, hx₃, hx₃e⟩ := hr3
    have hx₃' : x₃ = x₂ - x₁ := L.injective (by rw [hx₃e, map_sub])
    rw [hx₃'] at hx₃
    have hk := hminK x₁ x₂ ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₁)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₂)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₃)
    rw [← h6, covol_map L x₁ x₂, covol_map L p₁ p₂]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
  have hd := density_of_norm_poly (L '' F) hF' hFsym' hint' f1 f2 f3 hmin'
  rw [← himg, density_image_eq L _ hK hc] at hd
  exact hd

/-- Reduction of the conjecture to polygons: every symmetric convex body is sandwiched between
a symmetric convex polygon and a slightly enlarged copy of itself. -/
theorem main_of_poly (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    smoothedOctagonDensity ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  apply density_of_sandwich K hK hc hint
  intro ε hε
  obtain ⟨F, hFfin, hFsym, hKF, hFL⟩ := poly_approx K hK hc h0 hsym ε hε
  exact ⟨convexHull ℝ F, hKF, hFL,
    density_of_poly F hFfin hFsym (hint.mono (interior_mono hKF))⟩

/-- The last hypothesis of the open lemma is redundant: if every inscribed affinely regular
hexagon has determinant at least sqrt 3 / 2 and the area is below 2 sqrt 3 c, then every
inscribed affinely regular hexagon has 3 det < c area (Reinhardt's formula and the
circumscribed hexagon bound). -/
theorem hmax_of_hmin (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      Real.sqrt 3 / 2 ≤ covol q₁ q₂)
    (hlt : (volume K).toReal < 2 * Real.sqrt 3 * smoothedOctagonDensity)
    (p₁ p₂ : E) (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1) :
    3 * covol p₁ p₂ < smoothedOctagonDensity * (volume K).toReal := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hV : 0 < (volume K).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hint).ne'
      hK.measure_lt_top.ne
  have hB := density_ge_three_covol_div_vol K hK hc hint hsym p₁ p₂ h1 h2 h3
  have hle := density_le_of_hexagon_lower K hK hc hint hsym (Real.sqrt 3 / 2) (by positivity)
    hmin
  have h := le_trans hB hle
  rw [div_le_div_iff₀ hV (by positivity)] at h
  have h2' := mul_lt_mul_of_pos_left hlt hV
  have h3' : (3 * covol p₁ p₂) * (2 * Real.sqrt 3) <
      (smoothedOctagonDensity * (volume K).toReal) * (2 * Real.sqrt 3) := by
    nlinarith
  exact lt_of_mul_lt_mul_right h3' (by positivity)

/-- Minkowski's convex body theorem in the plane, gauge form: a lattice with no nonzero point
of gauge less than one has determinant at least a quarter of the area of the body. -/
theorem minkowski_of_admissible (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (u₁ u₂ : E)
    (hcov : covol u₁ u₂ ≠ 0)
    (hadm : ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → 1 ≤ gauge K ((m : ℝ) • u₁ + (n : ℝ) • u₂)) :
    (volume K).toReal ≤ 4 * covol u₁ u₂ := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  obtain ⟨p₁, p₂, g1, g2, g3, hle⟩ := hexagon_of_admissible K hK hc h0 hsym u₁ u₂ hcov hadm
  have hb := (covol_bounds_of_hexagon K hK hc hint hsym p₁ p₂ g1 g2 g3).1
  linarith

/-- Mahler's bound in terms of a smallest inscribed affinely regular hexagon of determinant d:
the area of the body is at least 2 sqrt 3 d (and at most 4 d by covol_bounds_of_hexagon). The
conjecture asks for 4 c d. -/
theorem area_ge_of_min_hexagon (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) (p₁ p₂ : E)
    (h1 : gauge K p₁ = 1) (h2 : gauge K p₂ = 1) (h3 : gauge K (p₂ - p₁) = 1)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      covol p₁ p₂ ≤ covol q₁ q₂) :
    2 * Real.sqrt 3 * covol p₁ p₂ ≤ (volume K).toReal := by
  have hcov := covol_ne_zero_of_hexagon K hsym p₁ p₂ h1 h2 h3
  have hd : 0 < covol p₁ p₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov)
  have hM := sqrt_three_div_two_le_density K hK hc hint hsym
  rw [density_eq_of_min_hexagon K hK hc hint hsym p₁ p₂ h1 h2 h3 hmin,
    le_div_iff₀ (by positivity)] at hM
  have e : Real.sqrt 3 / 2 * (4 * covol p₁ p₂) = 2 * Real.sqrt 3 * covol p₁ p₂ := by ring
  rw [e] at hM
  exact hM

/-- The proved area window for the class of the open lemma: if the regular hexagon is a
smallest inscribed affinely regular hexagon of K, then 3 <= area K <= 2 sqrt 3. The open lemma
asks for area K >= 2 sqrt 3 c (about 3.126). -/
theorem area_window_of_min_regular (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K)
    (hn1 : gauge K (!₂[1, 0] : E) = 1)
    (hn2 : gauge K (!₂[1 / 2, Real.sqrt 3 / 2] : E) = 1)
    (hn3 : gauge K ((!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0]) = 1)
    (hmin : ∀ q₁ q₂ : E, gauge K q₁ = 1 → gauge K q₂ = 1 → gauge K (q₂ - q₁) = 1 →
      Real.sqrt 3 / 2 ≤ covol q₁ q₂) :
    3 ≤ (volume K).toReal ∧ (volume K).toReal ≤ 2 * Real.sqrt 3 :=
  ⟨area_ge_three_of_min_regular K hK hc hint hsym hmin,
    (area_bounds_of_regular_hexagon K hK hc hint hsym hn1 hn2 hn3).2⟩

/-- The lattice packing density of a symmetric convex body is positive. -/
theorem density_pos (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    0 < latticePackingDensity K :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (three_quarters_le_density K hK hc hint hsym)

/-- Interface lemma: any packing lattice certifies a lower bound for the density. -/
theorem le_density_of_packs (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (b₁ b₂ : E)
    (hcov : covol b₁ b₂ ≠ 0) (hP : Packs K b₁ b₂) :
    (volume K).toReal / covol b₁ b₂ ≤ latticePackingDensity K := by
  unfold latticePackingDensity
  exact le_csSup (bddAbove_density K hK hc) ⟨b₁, b₂, hcov, hP, rfl⟩

/-- The density of the smoothed octagon is positive. -/
theorem smoothedOctagonDensity_pos : 0 < smoothedOctagonDensity :=
  lt_trans (by norm_num : (0 : ℝ) < 9 / 10) smoothedOctagonDensity_bounds.1

/-- Interface lemma: a packing lattice whose density is at least the smoothed octagon constant
proves the conjectured inequality for the body. -/
theorem reinhardt_of_packs (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K) (b₁ b₂ : E)
    (hcov : covol b₁ b₂ ≠ 0) (hP : Packs K b₁ b₂)
    (h : smoothedOctagonDensity ≤ (volume K).toReal / covol b₁ b₂) :
    smoothedOctagonDensity ≤ latticePackingDensity K :=
  h.trans (le_density_of_packs K hK hc b₁ b₂ hcov hP)

/-- The reduction is lossless: the statement of the open lemma core_min (even without its last
hypothesis) follows from the target. Together with main_of_poly the open lemma is equivalent to
Reinhardt's conjecture. -/
theorem core_min_of_target
    (hmain : ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ x ∈ K, -x ∈ K) → smoothedOctagonDensity ≤ latticePackingDensity K) :
    ∀ F : Set E, F.Finite → (∀ x ∈ F, -x ∈ F) →
    (interior (convexHull ℝ F)).Nonempty →
    (!₂[1, 0] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) ∈ frontier (convexHull ℝ F) →
    (!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0] ∈ frontier (convexHull ℝ F) →
    (∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) → Real.sqrt 3 / 2 ≤ covol p₁ p₂) →
    2 * Real.sqrt 3 * smoothedOctagonDensity ≤ (volume (convexHull ℝ F)).toReal := by
  intro F hF hFsym hint hn1 hn2 hn3 hmin
  have hK : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hc : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hsub : convexHull ℝ F ⊆ -convexHull ℝ F :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ F (hFsym x hx)))
      (convex_convexHull ℝ F).neg
  have hsym : ∀ x ∈ convexHull ℝ F, -x ∈ convexHull ℝ F := fun x hx => Set.mem_neg.mp (hsub hx)
  have h0 : convexHull ℝ F ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior _ hc hint hsym)
  have hmin' : ∀ q₁ q₂ : E, gauge (convexHull ℝ F) q₁ = 1 → gauge (convexHull ℝ F) q₂ = 1 →
      gauge (convexHull ℝ F) (q₂ - q₁) = 1 → Real.sqrt 3 / 2 ≤ covol q₁ q₂ :=
    fun q₁ q₂ a b c => hmin q₁ q₂ ((gauge_eq_one_iff_mem_frontier hc h0).mp a)
      ((gauge_eq_one_iff_mem_frontier hc h0).mp b) ((gauge_eq_one_iff_mem_frontier hc h0).mp c)
  exact (reinhardt_iff_area_of_min_regular _ hK hc hint hsym
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn1)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn2)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn3) hmin').mp (hmain _ hK hc hint hsym)

/-- The conjecture for normalized centrally symmetric convex polygons whose smallest inscribed
affinely regular hexagon is the regular one, from the open core. -/
theorem density_of_norm_poly' (H : CoreMinStatement) (F : Set E) (hF : F.Finite) (hFsym : ∀ x ∈ F, -x ∈ F)
    (hint : (interior (convexHull ℝ F)).Nonempty)
    (hn1 : (!₂[1, 0] : E) ∈ frontier (convexHull ℝ F))
    (hn2 : (!₂[1 / 2, Real.sqrt 3 / 2] : E) ∈ frontier (convexHull ℝ F))
    (hn3 : (!₂[1 / 2, Real.sqrt 3 / 2] : E) - !₂[1, 0] ∈ frontier (convexHull ℝ F))
    (hmin : ∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) → p₂ ∈ frontier (convexHull ℝ F) →
      p₂ - p₁ ∈ frontier (convexHull ℝ F) → Real.sqrt 3 / 2 ≤ covol p₁ p₂) :
    smoothedOctagonDensity ≤ latticePackingDensity (convexHull ℝ F) := by
  have hK : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hc : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hsub : convexHull ℝ F ⊆ -convexHull ℝ F :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ F (hFsym x hx)))
      (convex_convexHull ℝ F).neg
  have hsym : ∀ x ∈ convexHull ℝ F, -x ∈ convexHull ℝ F := fun x hx => Set.mem_neg.mp (hsub hx)
  have h0 : convexHull ℝ F ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior _ hc hint hsym)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hA := density_ge_of_hexagon _ hK hc hint hsym _ _
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn1)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn2)
    ((gauge_eq_one_iff_mem_frontier hc h0).mpr hn3)
  rw [covol_regular] at hA
  have hVpos : 0 < (volume (convexHull ℝ F)).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hint).ne'
      hK.measure_lt_top.ne
  by_cases hex : ∃ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) ∧
      p₂ ∈ frontier (convexHull ℝ F) ∧ p₂ - p₁ ∈ frontier (convexHull ℝ F) ∧
      smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal ≤ 3 * covol p₁ p₂
  · obtain ⟨p₁, p₂, f1, f2, f3, hle⟩ := hex
    have hB := density_ge_three_covol_div_vol _ hK hc hint hsym p₁ p₂
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f1)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f2)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr f3)
    refine le_trans ?_ hB
    rw [le_div_iff₀ hVpos]
    exact hle
  · have hmax : ∀ p₁ p₂ : E, p₁ ∈ frontier (convexHull ℝ F) →
        p₂ ∈ frontier (convexHull ℝ F) → p₂ - p₁ ∈ frontier (convexHull ℝ F) →
        3 * covol p₁ p₂ < smoothedOctagonDensity * (volume (convexHull ℝ F)).toReal := by
      intro p₁ p₂ f1 f2 f3
      by_contra hn
      exact hex ⟨p₁, p₂, f1, f2, f3, not_lt.mp hn⟩
    have hV := H F hF hFsym hint hn1 hn2 hn3 hmin hmax
    refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- The conjecture for centrally symmetric convex polygons: a linear change of coordinates
makes a smallest inscribed affinely regular hexagon regular. -/
theorem density_of_poly' (H : CoreMinStatement) (F : Set E) (hF : F.Finite) (hFsym : ∀ x ∈ F, -x ∈ F)
    (hint : (interior (convexHull ℝ F)).Nonempty) :
    smoothedOctagonDensity ≤ latticePackingDensity (convexHull ℝ F) := by
  have hK : IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ
  have hc : Convex ℝ (convexHull ℝ F) := convex_convexHull ℝ F
  have hsub : convexHull ℝ F ⊆ -convexHull ℝ F :=
    convexHull_min (fun x hx => Set.mem_neg.mpr (subset_convexHull ℝ F (hFsym x hx)))
      (convex_convexHull ℝ F).neg
  have hsym : ∀ x ∈ convexHull ℝ F, -x ∈ convexHull ℝ F := fun x hx => Set.mem_neg.mp (hsub hx)
  have h0 : convexHull ℝ F ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior _ hc hint hsym)
  obtain ⟨p₁, p₂, h1, h2, h3, hminK⟩ := exists_min_hexagon _ hK hc h0 hsym
  have hcov := covol_ne_zero_of_hexagon _ hsym p₁ p₂ h1 h2 h3
  obtain ⟨L, hL1, hL2⟩ := exists_normalizing_map p₁ p₂ hcov
  have himg : L '' convexHull ℝ F = convexHull ℝ (L '' F) :=
    (L : E →ₗ[ℝ] E).image_convexHull F
  have hfr0 : frontier (L '' convexHull ℝ F) = L '' frontier (convexHull ℝ F) :=
    (L.toHomeomorph.image_frontier _).symm
  have hfr : ∀ x : E, x ∈ frontier (convexHull ℝ F) →
      L x ∈ frontier (convexHull ℝ (L '' F)) := by
    intro x hx
    rw [← himg, hfr0]
    exact ⟨x, hx, rfl⟩
  have f1 := hfr p₁ ((gauge_eq_one_iff_mem_frontier hc h0).mp h1)
  have f2 := hfr p₂ ((gauge_eq_one_iff_mem_frontier hc h0).mp h2)
  have f3 := hfr (p₂ - p₁) ((gauge_eq_one_iff_mem_frontier hc h0).mp h3)
  rw [hL1] at f1
  rw [hL2] at f2
  rw [map_sub, hL1, hL2] at f3
  have hF' : (L '' F).Finite := hF.image _
  have hFsym' : ∀ x ∈ L '' F, -x ∈ L '' F := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hFsym x hx, map_neg L x⟩
  have hint' : (interior (convexHull ℝ (L '' F))).Nonempty := by
    rw [← himg]
    have h5 : interior (L '' convexHull ℝ F) = L '' interior (convexHull ℝ F) :=
      (L.toHomeomorph.image_interior _).symm
    rw [h5]
    exact hint.image _
  have h6 : covol (L p₁) (L p₂) = Real.sqrt 3 / 2 := by
    rw [hL1, hL2]
    exact covol_regular
  have hmin' : ∀ r₁ r₂ : E, r₁ ∈ frontier (convexHull ℝ (L '' F)) →
      r₂ ∈ frontier (convexHull ℝ (L '' F)) → r₂ - r₁ ∈ frontier (convexHull ℝ (L '' F)) →
      Real.sqrt 3 / 2 ≤ covol r₁ r₂ := by
    intro r₁ r₂ hr1 hr2 hr3
    rw [← himg, hfr0] at hr1 hr2 hr3
    obtain ⟨x₁, hx₁, rfl⟩ := hr1
    obtain ⟨x₂, hx₂, rfl⟩ := hr2
    obtain ⟨x₃, hx₃, hx₃e⟩ := hr3
    have hx₃' : x₃ = x₂ - x₁ := L.injective (by rw [hx₃e, map_sub])
    rw [hx₃'] at hx₃
    have hk := hminK x₁ x₂ ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₁)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₂)
      ((gauge_eq_one_iff_mem_frontier hc h0).mpr hx₃)
    rw [← h6, covol_map L x₁ x₂, covol_map L p₁ p₂]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
  have hd := density_of_norm_poly' H (L '' F) hF' hFsym' hint' f1 f2 f3 hmin'
  rw [← himg, density_image_eq L _ hK hc] at hd
  exact hd

/-- Reduction of the conjecture to polygons: every symmetric convex body is sandwiched between
a symmetric convex polygon and a slightly enlarged copy of itself. -/
theorem main_of_core (H : CoreMinStatement) (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsym : ∀ x ∈ K, -x ∈ K) :
    smoothedOctagonDensity ≤ latticePackingDensity K := by
  have h0 : K ∈ nhds (0 : E) :=
    mem_interior_iff_mem_nhds.mp (zero_mem_interior K hc hint hsym)
  apply density_of_sandwich K hK hc hint
  intro ε hε
  obtain ⟨F, hFfin, hFsym, hKF, hFL⟩ := poly_approx K hK hc h0 hsym ε hε
  exact ⟨convexHull ℝ F, hKF, hFL,
    density_of_poly' H F hFfin hFsym (hint.mono (interior_mono hKF))⟩

/-- Reinhardt's conjecture is EQUIVALENT to the open lemma (both directions are proved without
any open step): main_of_core and core_min_of_target. -/
theorem reinhardt_iff_core :
    (∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∀ x ∈ K, -x ∈ K) → smoothedOctagonDensity ≤ latticePackingDensity K) ↔
      CoreMinStatement := by
  constructor
  · intro hmain
    unfold CoreMinStatement
    intro F hF hFsym hint hn1 hn2 hn3 hmin _
    exact core_min_of_target hmain F hF hFsym hint hn1 hn2 hn3 hmin
  · intro H K hK hc hint hsym
    exact main_of_core H K hK hc hint hsym

end OMA.ReinhardtAux

theorem OMA.solution : type_of% @OMA.S_wp_reinhardt_s_conjecture.main := by
  intro K hK hc hint hsym
  exact OMA.ReinhardtAux.main_of_poly K hK hc hint hsym
