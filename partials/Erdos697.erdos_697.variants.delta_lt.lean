import FormalConjectures.ErdosProblems.«697»

/-!
Proof of Erdos Problem 697 (delta_lt):
Using periodicity with period P = prod_{d in D} d, the density delta(m, alpha)
equals the fraction of residues in [0, P) divisible by some d in D, which is at
most sum_{d in D} 1/d <= (1/m) sum_{k=1}^K 1/k <= (1 + log K)/m < (m^alpha + 1)/m.
-/

-- Problem: Erdős Problem 697 — delta lt
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/697.lean:52 (declaration Erdos697.erdos_697.variants.delta_lt)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Set Real
open scoped Topology

private lemma sum_inv_Icc_le_one_add_log :
    ∀ K : ℕ, 1 ≤ K → ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  intro K hK
  induction K with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp
    | succ r =>
      have hn : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
      have hih := ih hn
      have hIcc : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hpos1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
      have hlog : Real.log ((r + 1 : ℕ) / (r + 2 : ℕ) : ℝ) ≤
          ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hsub : ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) - 1 = -(1 / ((r + 2 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hsub] at hlog
      linarith

private lemma card_multiples_in_range {P d : ℕ} (hd : 0 < d) (hdvd : d ∣ P) :
    ((Finset.range P).filter (fun k => d ∣ k)).card = P / d := by
  have hEq : (Finset.range P).filter (fun k => d ∣ k) =
      (Finset.range (P / d)).image (fun j => j * d) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, mul_comm j d⟩
      have hP : d * (P / d) = P := Nat.mul_div_cancel' hdvd
      rw [← hP] at hk
      exact Nat.lt_of_mul_lt_mul_left hk
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ⟨j, mul_comm j d⟩⟩
      calc j * d < (P / d) * d := Nat.mul_lt_mul_of_pos_right hj hd
        _ = P := Nat.div_mul_cancel hdvd
  rw [hEq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab),
    Finset.card_range]

private lemma periodic_hasDensity (p : ℕ → Prop) [DecidablePred p] {P : ℕ} (hP : 0 < P)
    (hper : ∀ n, p (n + P) ↔ p n) :
    Set.HasDensity {n : ℕ | p n} (((Finset.range P).filter p).card / (P : ℝ)) := by
  let c (n : ℕ) : ℕ := ((Finset.range n).filter p).card
  have hshift : ∀ n, ((Finset.range n).filter (fun k => p (k + P))).card = c n := by
    intro n
    congr 1
    ext k
    simp [hper]
  have hadd : ∀ a, c (a + P) = c a + c P := by
    intro a
    simp only [c, ← Nat.count_eq_card_filter_range]
    rw [Nat.count_add']
    have hs : Nat.count (fun k => p (k + P)) a = Nat.count p a := by
      simp only [Nat.count_eq_card_filter_range]
      exact hshift a
    rw [hs]
  have hblocks : ∀ q r, c (q * P + r) = q * c P + c r := by
    intro q r
    induction q with
    | zero => simp [c]
    | succ q ih =>
      rw [Nat.succ_mul, add_right_comm, hadd, ih]
      ring
  have hdecomp : ∀ n, c n = (n / P) * c P + c (n % P) := by
    intro n
    have h := hblocks (n / P) (n % P)
    rwa [mul_comm (n / P) P, Nat.div_add_mod] at h
  have hfull : Tendsto (fun n : ℕ => ((n / P : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (P : ℝ)⁻¹) := by
    refine ((tendsto_nat_floor_mul_div_atTop (a := (P : ℝ)⁻¹) (by positivity)).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    dsimp only [Function.comp_def]
    rw [← div_eq_inv_mul, Nat.floor_div_eq_div]
  have hrest : Tendsto (fun n : ℕ => (c (n % P) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (P : ℝ) / (n : ℝ)) atTop (𝓝 0))
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have hle : c (n % P) ≤ n % P := by
      calc c (n % P) ≤ (Finset.range (n % P)).card := Finset.card_filter_le (Finset.range (n % P)) p
        _ = n % P := Finset.card_range (n % P)
    exact_mod_cast le_trans hle (Nat.mod_lt n hP).le
  have hlim : Tendsto (fun n : ℕ => ((n / P : ℕ) : ℝ) / (n : ℝ) * (c P : ℝ) + (c (n % P) : ℝ) / (n : ℝ))
      atTop (𝓝 ((c P : ℝ) / (P : ℝ))) := by
    have h := (hfull.mul_const (c P : ℝ)).add hrest
    simpa [div_eq_inv_mul, mul_comm] using h
  refine hlim.congr fun n => ?_
  change _ = (({k | p k} ∩ Set.univ ∩ Set.Iio n).ncard : ℝ) / ((Set.univ ∩ Set.Iio n).ncard : ℝ)
  have hcard : ({k | p k} ∩ Set.Iio n).ncard = c n := by
    rw [show {k | p k} ∩ Set.Iio n = ↑((Finset.range n).filter p) by
      ext k; simp [and_comm], Set.ncard_coe_finset]
  rw [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat, hcard, hdecomp n,
    Nat.cast_add, Nat.cast_mul, add_div, div_mul_eq_mul_div]

theorem OMA.solution : type_of% @Erdos697.erdos_697.variants.delta_lt := by
  classical
  intro m α hm
  let B : ℝ := Real.exp ((m : ℝ) ^ α)
  let p (n : ℕ) : Prop := ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B ∧ d ∣ n
  let D : Finset ℕ := (Finset.range ⌈B⌉₊).filter (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B)
  have hmemD : ∀ d : ℕ, d ∈ D ↔ d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 B := by
    intro d
    simp only [D, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro h
    exact Nat.lt_ceil.mpr h.2.2
  have hp_iff : ∀ n, p n ↔ ∃ d ∈ D, d ∣ n := by
    intro n
    simp only [p, hmemD, and_assoc]
  let P : ℕ := D.prod id
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun d hd => ?_
    have h1 : (1 : ℝ) < (d : ℝ) := ((hmemD d).mp hd).2.1
    exact_mod_cast lt_trans zero_lt_one h1
  have hdvdP : ∀ d ∈ D, d ∣ P := fun d hd => Finset.dvd_prod_of_mem id hd
  have hper : ∀ n, p (n + P) ↔ p n := by
    intro n
    simp only [hp_iff]
    refine exists_congr fun d => and_congr_right fun hd => ?_
    exact (Nat.dvd_add_iff_left (hdvdP d hd)).symm
  have hdens : Set.HasDensity {n : ℕ | p n} (((Finset.range P).filter p).card / (P : ℝ)) :=
    periodic_hasDensity p hP_pos hper
  have hex : ∃ δ, Set.HasDensity {n : ℕ | p n} δ := ⟨_, hdens⟩
  have hδ_dens : Set.HasDensity {n : ℕ | p n} (Erdos697.δ m α) := hex.choose_spec
  have hδ_eq : Erdos697.δ m α = ((Finset.range P).filter p).card / (P : ℝ) :=
    tendsto_nhds_unique hδ_dens hdens
  rw [hδ_eq]
  have hcard_le : ((Finset.range P).filter p).card ≤ ∑ d ∈ D, P / d := by
    have hsub : (Finset.range P).filter p ⊆ D.biUnion (fun d => (Finset.range P).filter (fun k => d ∣ k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at hk ⊢
      obtain ⟨d, hd, hdk⟩ := (hp_iff k).mp hk.2
      exact ⟨d, hd, hk.1, hdk⟩
    calc ((Finset.range P).filter p).card
        ≤ (D.biUnion (fun d => (Finset.range P).filter (fun k => d ∣ k))).card := Finset.card_le_card hsub
      _ ≤ ∑ d ∈ D, ((Finset.range P).filter (fun k => d ∣ k)).card := Finset.card_biUnion_le
      _ = ∑ d ∈ D, P / d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : 0 < d := by
            have h1 : (1 : ℝ) < (d : ℝ) := ((hmemD d).mp hd).2.1
            exact_mod_cast lt_trans zero_lt_one h1
          exact card_multiples_in_range hd_pos (hdvdP d hd)
  have hsum_bound : (((Finset.range P).filter p).card : ℝ) / (P : ℝ) ≤ ∑ d ∈ D, (1 : ℝ) / d := by
    have hP_posR : (0 : ℝ) < (P : ℝ) := by positivity
    calc (((Finset.range P).filter p).card : ℝ) / (P : ℝ)
        ≤ ((∑ d ∈ D, P / d : ℕ) : ℝ) / (P : ℝ) := by
          gcongr
      _ = ∑ d ∈ D, ((P / d : ℕ) : ℝ) / (P : ℝ) := by
          rw [Nat.cast_sum, Finset.sum_div]
      _ = ∑ d ∈ D, (1 : ℝ) / d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by
            have h1 : (1 : ℝ) < (d : ℝ) := ((hmemD d).mp hd).2.1
            exact lt_trans zero_lt_one h1
          have hmul : ((P / d : ℕ) : ℝ) * (d : ℝ) = (P : ℝ) := by
            exact_mod_cast Nat.div_mul_cancel (hdvdP d hd)
          rw [div_eq_div_iff hP_posR.ne' hd_pos.ne']
          linarith
  refine lt_of_le_of_lt hsum_bound ?_
  have hmR : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hD : D.Nonempty
  · let K : ℕ := D.sup (fun d => (d - 1) / m)
    obtain ⟨dmax, hdmaxD, hdmaxEq⟩ := Finset.exists_mem_eq_sup D hD (fun d => (d - 1) / m)
    have hKeq : K = (dmax - 1) / m := hdmaxEq
    have hd_form : ∀ d ∈ D, 1 ≤ (d - 1) / m ∧ ((d - 1) / m) * m + 1 = d := by
      intro d hd
      have hmod : d ≡ 1 [MOD m] := ((hmemD d).mp hd).1
      have hd1 : 1 < d := by exact_mod_cast ((hmemD d).mp hd).2.1
      have hdvd : m ∣ d - 1 := (Nat.modEq_iff_dvd' (le_of_lt hd1)).mp hmod.symm
      have hmul : ((d - 1) / m) * m = d - 1 := Nat.div_mul_cancel hdvd
      refine ⟨?_, by omega⟩
      by_contra hlt
      have h0 : (d - 1) / m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
      rw [h0, zero_mul] at hmul
      omega
    have hK_ge : 1 ≤ K := by
      rw [hKeq]
      exact (hd_form dmax hdmaxD).1
    have hK_lt_exp : (K : ℝ) < B := by
      have h1 : K * m + 1 = dmax := by
        rw [hKeq]
        exact (hd_form dmax hdmaxD).2
      have h2 : K < dmax := by
        have : K * 1 ≤ K * m := Nat.mul_le_mul_left K hm
        omega
      have h3 : (dmax : ℝ) < B := ((hmemD dmax).mp hdmaxD).2.2
      exact lt_trans (by exact_mod_cast h2) h3
    have hlogK : Real.log (K : ℝ) < (m : ℝ) ^ α := by
      have hKR : (0 : ℝ) < (K : ℝ) := by positivity
      exact (Real.log_lt_iff_lt_exp hKR).mpr hK_lt_exp
    have hDsub : D ⊆ (Finset.Icc 1 K).image (fun k => k * m + 1) := by
      intro d hd
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨(d - 1) / m, ⟨(hd_form d hd).1, ?_⟩, (hd_form d hd).2⟩
      exact Finset.le_sup (f := fun d => (d - 1) / m) hd
    have hinj : Set.InjOn (fun k => k * m + 1) (Finset.Icc 1 K : Set ℕ) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm (Nat.succ.inj hab)
    have hsum1 : ∑ d ∈ D, (1 : ℝ) / d ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
      calc ∑ d ∈ D, (1 : ℝ) / d
          ≤ ∑ d ∈ (Finset.Icc 1 K).image (fun k => k * m + 1), (1 : ℝ) / d :=
            Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun _ _ _ => by positivity)
        _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) :=
            Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
    have hsum2 : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) ≤
        (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : (0 : ℝ) < (k : ℝ) * (m : ℝ) := by positivity
      have hle : (k : ℝ) * (m : ℝ) ≤ ((k * m + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      calc (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)
          ≤ (1 : ℝ) / ((k : ℝ) * (m : ℝ)) := one_div_le_one_div_of_le hkm hle
        _ = (1 / (m : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by ring
    have hharm := sum_inv_Icc_le_one_add_log K hK_ge
    calc ∑ d ∈ D, (1 : ℝ) / d
        ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := le_trans hsum1 hsum2
      _ ≤ (1 / (m : ℝ)) * (1 + Real.log (K : ℝ)) := by gcongr
      _ < (1 / (m : ℝ)) * (1 + (m : ℝ) ^ α) := by gcongr
      _ = ((m : ℝ) ^ α + 1) / (m : ℝ) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    rw [hD, Finset.sum_empty]
    have hpow : (0 : ℝ) < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmR α
    positivity
