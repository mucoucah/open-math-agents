import OMAStatements.S_mo_158896

-- Problem: mo-158896 (https://mathoverflow.net/questions/158896)
-- Credit: @mucoucah; mathematical argument from https://mathoverflow.net/a/158990 by Donu Arapura

open OMA.S_mo_158896

namespace OMA.P158896

/-- The absolute Galois group of `ℚ`. -/
abbrev Gal : Type := Qbar ≃ₐ[ℚ] Qbar

instance instIsAlg : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ

instance instIsAlgClosure : IsAlgClosure ℚ Qbar := ⟨AlgebraicClosure.isAlgClosed ℚ, instIsAlg⟩

instance instIsGal : IsGalois ℚ Qbar := IsAlgClosure.isGalois ℚ Qbar

/-- Shortcut instances: they keep instance synthesis on `Ẑ(1)` shallow. -/
noncomputable instance instCGU : CommGroup Qbarˣ := inferInstance

noncomputable instance instCGZ : CommGroup Zhat1 := inferInstance

/-- The class of `q` in `ℚ/ℤ`, written multiplicatively. -/
noncomputable def mkq (q : ℚ) : Multiplicative QmodZ :=
  Multiplicative.ofAdd (QuotientAddGroup.mk q)

theorem mkq_add (a b : ℚ) : mkq (a + b) = mkq a * mkq b := rfl

theorem mkq_zero : mkq 0 = 1 := rfl

theorem mkq_surj (x : Multiplicative QmodZ) : ∃ q, x = mkq q := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  exact ⟨q, by rw [mkq, hq]; rfl⟩

theorem mkq_nsmul (n : ℕ) (a : ℚ) : mkq (n • a) = mkq a ^ n := rfl

theorem mkq_zsmul (n : ℤ) (a : ℚ) : mkq (n • a) = mkq a ^ n := rfl

theorem mkq_one : mkq 1 = 1 := by
  have h : (QuotientAddGroup.mk (1 : ℚ) : QmodZ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples 1
  rw [mkq, h]; rfl

/-- The class of `1/n`. -/
noncomputable def u (n : ℕ) : Multiplicative QmodZ := mkq ((n : ℚ)⁻¹)

theorem u_pow_self (n : ℕ) (hn : 0 < n) : u n ^ n = 1 := by
  rw [u, ← mkq_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), mkq_one]

theorem u_mul_pow (d n : ℕ) (hd : 0 < d) : u (d * n) ^ d = u n := by
  rw [u, ← mkq_nsmul, u]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  field_simp

theorem galAct_apply (σ : Gal) (f : Zhat1) (x : Multiplicative QmodZ) :
    galAct σ f x = Units.map (σ : Qbar →* Qbar) (f x) := rfl

end OMA.P158896

namespace OMA.P158896

open scoped Pointwise

theorem zhat_continuous_iff {X : Type*} [TopologicalSpace X] (g : X → Zhat1) :
    Continuous g ↔ ∀ y, IsLocallyConstant (fun a => g a y) := by
  let _i : TopologicalSpace Qbar := ⊥
  have _d : DiscreteTopology Qbar := ⟨rfl⟩
  have h1 : Continuous g ↔
      Continuous (fun (a : X) (x : Multiplicative QmodZ) => ((g a x : Qbarˣ) : Qbar)) :=
    continuous_induced_rng
  rw [h1, continuous_pi_iff]
  refine forall_congr' fun y => ?_
  rw [← IsLocallyConstant.iff_continuous]
  constructor
  · intro h
    exact IsLocallyConstant.desc _ (fun z : Qbarˣ => (z : Qbar)) h Units.val_injective
  · intro h
    exact h.comp _

theorem zhat_eval_locConst (y : Multiplicative QmodZ) :
    IsLocallyConstant (fun f : Zhat1 => f y) :=
  (zhat_continuous_iff (fun f : Zhat1 => f)).mp continuous_id y

theorem sd_continuous_iff {N' H' : Type} [Group N'] [Group H'] [TopologicalSpace N']
    [TopologicalSpace H'] (φ : H' →* MulAut N') {X : Type*} [TopologicalSpace X]
    (g : X → N' ⋊[φ] H') :
    Continuous g ↔ Continuous (fun a => (g a).left) ∧ Continuous (fun a => (g a).right) := by
  have h1 : Continuous g ↔ Continuous (fun a => ((g a).left, (g a).right)) :=
    continuous_induced_rng
  rw [h1, continuous_prodMk]

theorem sd_continuous_left {N' H' : Type} [Group N'] [Group H'] [TopologicalSpace N']
    [TopologicalSpace H'] (φ : H' →* MulAut N') :
    Continuous (fun a : N' ⋊[φ] H' => a.left) :=
  ((sd_continuous_iff φ (fun a : N' ⋊[φ] H' => a)).mp continuous_id).1

theorem sd_continuous_right {N' H' : Type} [Group N'] [Group H'] [TopologicalSpace N']
    [TopologicalSpace H'] (φ : H' →* MulAut N') :
    Continuous (fun a : N' ⋊[φ] H' => a.right) :=
  ((sd_continuous_iff φ (fun a : N' ⋊[φ] H' => a)).mp continuous_id).2

theorem gal_eval_locConst (z : Qbar) : IsLocallyConstant (fun σ : Gal => σ z) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ₀
  refine ⟨σ₀ • (MulAction.stabilizer Gal z : Set Gal),
    (stabilizer_isOpen_of_isIntegral z).leftCoset σ₀, ⟨1, Subgroup.one_mem _, mul_one _⟩, ?_⟩
  rintro σ' ⟨s, hs, rfl⟩
  have hs' : s z = z := hs
  change σ₀ (s z) = σ₀ z
  rw [hs']

theorem exists_common_den (I : Finset (Multiplicative QmodZ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ x ∈ I, ∃ k : ℤ, x = u M ^ k := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨M, hM, hs⟩ := ih
    obtain ⟨q, rfl⟩ := mkq_surj a
    refine ⟨q.den * M, Nat.mul_pos q.den_pos hM, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨M * q.num, ?_⟩
      rw [u, ← mkq_zsmul]
      congr 1
      have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      rw [zsmul_eq_mul]
      nth_rewrite 1 [← hq]
      push_cast
      field_simp
    · obtain ⟨k, rfl⟩ := hs x hx
      refine ⟨q.den * k, ?_⟩
      rw [zpow_mul, zpow_natCast, u_mul_pow _ _ q.den_pos]

theorem nhds_one_zhat (U : Set Zhat1) (hU : U ∈ nhds (1 : Zhat1)) :
    ∃ M : ℕ, 0 < M ∧ ∀ f : Zhat1, f (u M) = 1 → f ∈ U := by
  let _i : TopologicalSpace Qbar := ⊥
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨O, hO, hOU⟩ := hU
  rw [mem_nhds_iff] at hO
  obtain ⟨O', hO'O, hO'open, h1⟩ := hO
  obtain ⟨I, v, hv, hI⟩ := (isOpen_pi_iff.mp hO'open) _ h1
  obtain ⟨M, hM, hMI⟩ := exists_common_den I
  refine ⟨M, hM, fun f hf => hOU (hO'O (hI ?_))⟩
  intro x hx
  obtain ⟨k, rfl⟩ := hMI x hx
  have h2 : f (u M ^ k) = 1 := by rw [map_zpow, hf, one_zpow]
  have h3 := (hv _ hx).2
  simpa [h2] using h3

theorem open_subgroup_contains (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ M : ℕ, 0 < M ∧ ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧
      ∀ (f : Zhat1) (σ : Gal), f (u M) = 1 → σ ∈ E.fixingSubgroup → (⟨f, σ⟩ : G) ∈ H := by
  have h1 : (H : Set G) ∈ nhds (1 : G) := hH.mem_nhds H.one_mem
  rw [nhds_induced, Filter.mem_comap] at h1
  obtain ⟨O, hO, hOH⟩ := h1
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hO
  obtain ⟨M, hM, hMU⟩ := nhds_one_zhat U hU
  obtain ⟨E, hE, hEW⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar W).mp hW
  exact ⟨M, hM, E, hE, fun f σ hf hσ => hOH (hUW ⟨hMU f hf, hEW hσ⟩)⟩

end OMA.P158896

namespace OMA.P158896

theorem mkq_div_pow (N : ℕ) (hN : 0 < N) (q : ℚ) : mkq (q / N) ^ N = mkq q := by
  rw [← mkq_nsmul]
  congr 1
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [nsmul_eq_mul]
  field_simp

theorem pow_injective_zhat (N : ℕ) (hN : 0 < N) (f g : Zhat1) (h : f ^ N = g ^ N) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨q, rfl⟩ := mkq_surj x
  rw [← mkq_div_pow N hN q, map_pow, map_pow, ← MonoidHom.pow_apply, ← MonoidHom.pow_apply, h]

theorem exists_root (N : ℕ) (hN : 0 < N) (f : Zhat1) (hf : f (u N) = 1) :
    ∃ g : Zhat1, g ^ N = f := by
  let φ : ℚ →+ Additive Qbarˣ :=
    { toFun := fun q => Additive.ofMul (f (mkq (q / N)))
      map_zero' := by rw [zero_div, mkq_zero, map_one]; rfl
      map_add' := fun a b => by rw [add_div, mkq_add, map_mul]; rfl }
  have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ φ.ker := by
    apply AddSubgroup.zmultiples_le_of_mem
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (f (mkq (1 / (N : ℚ)))) = 0
    rw [one_div]
    change Additive.ofMul (f (u N)) = 0
    rw [hf]; rfl
  refine ⟨AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ φ hker), ?_⟩
  refine MonoidHom.ext fun x => ?_
  obtain ⟨q, rfl⟩ := mkq_surj x
  rw [MonoidHom.pow_apply]
  change (f (mkq (q / N))) ^ N = f (mkq q)
  rw [← map_pow, mkq_div_pow N hN q]

theorem exists_level (A : Subgroup Zhat1) (M : ℕ) (hM : 0 < M)
    (hA : ∀ f : Zhat1, f (u M) = 1 → f ∈ A) :
    ∃ N : ℕ, 0 < N ∧ ∀ f : Zhat1, f ∈ A ↔ f (u N) = 1 := by
  classical
  let P : ℕ → Prop := fun n => 0 < n ∧ ∀ f : Zhat1, f (u n) = 1 → f ∈ A
  have hex : ∃ n, P n := ⟨M, hM, hA⟩
  obtain ⟨hN, hNA⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hN, fun f => ⟨fun hf => ?_, hNA f⟩⟩
  set N := Nat.find hex with hNdef
  set ζ : Qbarˣ := f (u N) with hζ
  have hζN : ζ ^ N = 1 := by rw [hζ, ← map_pow, u_pow_self N hN, map_one]
  have hd : orderOf ζ ∣ N := orderOf_dvd_of_pow_eq_one hζN
  obtain ⟨N', hN'⟩ := hd
  have hdpos : 0 < orderOf ζ :=
    Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul] at hN'; omega)
  have hN'pos : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hP : P N' := by
    refine ⟨hN'pos, fun g hg => ?_⟩
    have h1 : g (u N) ^ orderOf ζ = 1 := by
      rw [← map_pow, hN', u_mul_pow _ _ hdpos, hg]
    have hprim : IsPrimitiveRoot (ζ : Qbar) (orderOf ζ) :=
      IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf ζ)
    have _nz : NeZero (orderOf ζ) := ⟨hdpos.ne'⟩
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := ((g (u N) : Qbarˣ) : Qbar))
      (by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one])
    have hi' : ζ ^ i = g (u N) := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hi)
    have h2 : (g * (f ^ i)⁻¹) (u N) = 1 := by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, ← hζ, hi', mul_inv_cancel]
    have h3 := hNA _ h2
    have h4 : g = (g * (f ^ i)⁻¹) * f ^ i := (inv_mul_cancel_right g (f ^ i)).symm
    rw [h4]
    exact A.mul_mem h3 (A.pow_mem hf i)
  have hle : N ≤ N' := Nat.find_min' hex hP
  have hone : orderOf ζ = 1 := by nlinarith
  exact orderOf_eq_one_iff.mp hone

theorem units_zroot (n : ℤ) (hn : n ≠ 0) (b : Qbarˣ) : ∃ y : Qbarˣ, y ^ n = b := by
  have key : ∀ (m : ℕ), 0 < m → ∀ b : Qbarˣ, ∃ y : Qbarˣ, y ^ m = b := by
    intro m hm b
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b : Qbar) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact b.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
  rcases Int.natAbs_eq n with h | h
  · obtain ⟨y, hy⟩ := key n.natAbs (Int.natAbs_pos.mpr hn) b
    exact ⟨y, by rw [h, zpow_natCast, hy]⟩
  · obtain ⟨y, hy⟩ := key n.natAbs (Int.natAbs_pos.mpr hn) b⁻¹
    exact ⟨y, by rw [h, zpow_neg, zpow_natCast, hy, inv_inv]⟩

theorem exists_rho (N : ℕ) (hN : 0 < N) (β : Qbarˣ) :
    ∃ ρ : ℚ → Qbarˣ, (∀ a b, ρ (a + b) = ρ a * ρ b) ∧ ρ ((N : ℚ)⁻¹) = β := by
  have hbaer : Module.Baer ℤ (Additive Qbarˣ) := by
    have _dv : DivisibleBy (Additive Qbarˣ) ℤ := divisibleByOfSMulRightSurj _ _ (fun {n} hn a => by
      obtain ⟨y, hy⟩ := units_zroot n hn a.toMul
      exact ⟨Additive.ofMul y, by
        change n • Additive.ofMul y = a
        rw [← ofMul_zpow, hy]; rfl⟩)
    exact Module.Baer.of_divisible _
  have hN' : (N : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN.ne')
  let f : ℤ →+ ℚ := (zmultiplesHom ℚ) ((N : ℚ)⁻¹)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 : (a : ℚ) * (N : ℚ)⁻¹ = b * (N : ℚ)⁻¹ := by simpa [f] using hab
    exact_mod_cast mul_right_cancel₀ hN' h1
  obtain ⟨h, hh⟩ := hbaer.extension_property_addMonoidHom f hf
    ((zmultiplesHom (Additive Qbarˣ)) (Additive.ofMul β))
  refine ⟨fun q => (h q).toMul, fun a b => by
    change (h (a + b)).toMul = (h a).toMul * (h b).toMul
    rw [map_add]; rfl, ?_⟩
  have h2 := DFunLike.congr_fun hh 1
  simpa [f] using congrArg Additive.toMul h2

end OMA.P158896

namespace OMA.P158896

theorem sd_mul_inv_right (a : G) : a * (⟨1, a.right⟩ : G)⁻¹ = ⟨a.left, 1⟩ := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    change a.left * (galAct a.right) ((galAct a.right⁻¹) (1 : Zhat1)⁻¹) = a.left
    rw [inv_one, map_one, map_one, mul_one]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    exact mul_inv_cancel _

theorem sd_one_mul (a b : Zhat1) (σ : Gal) : (⟨a, 1⟩ : G) * ⟨b, σ⟩ = ⟨a * b, σ⟩ := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left]
    change a * (galAct 1) b = a * b
    rw [map_one]; rfl
  · rw [SemidirectProduct.mul_right]
    exact one_mul _

theorem sd_mul_inv_same (a b : Zhat1) (σ : Gal) :
    (⟨a, σ⟩ : G) * (⟨b, σ⟩ : G)⁻¹ = ⟨a * b⁻¹, 1⟩ := by
  apply SemidirectProduct.ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.inv_left]
    change a * (galAct σ) ((galAct σ⁻¹) b⁻¹) = a * b⁻¹
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  · rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    exact mul_inv_cancel _

theorem hilbert90 (H : Subgroup G) (N : ℕ) (E : IntermediateField ℚ Qbar)
    [FiniteDimensional ℚ E]
    (hE : ∀ σ : Gal, σ ∈ E.fixingSubgroup → (⟨1, σ⟩ : G) ∈ H)
    (hN : ∀ f : Zhat1, (⟨f, 1⟩ : G) ∈ H → f (u N) = 1) :
    ∃ β : Qbarˣ, ∀ h ∈ H,
      Units.map ((h.right : Gal) : Qbar →* Qbar) β = β * h.left (u N) := by
  classical
  let χ : G → Qbar := fun h => ((h.left (u N) : Qbarˣ) : Qbar)
  have hχmul : ∀ a b : G, χ (a * b) = χ a * a.right (χ b) := by
    intro a b
    change (((a * b).left (u N) : Qbarˣ) : Qbar) = _
    rw [SemidirectProduct.mul_left, MonoidHom.mul_apply, Units.val_mul]
    rfl
  have hχne : ∀ a : G, χ a ≠ 0 := fun a => Units.ne_zero _
  let r : G → (E →ₐ[ℚ] Qbar) := fun h => ((h.right : Gal) : Qbar →ₐ[ℚ] Qbar).comp E.val
  have key : ∀ a ∈ H, ∀ b ∈ H, r a = r b → χ a = χ b := by
    intro a ha b hb hab
    have hg : a⁻¹ * b ∈ H := H.mul_mem (H.inv_mem ha) hb
    have hfix : (a⁻¹ * b).right ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h1 : a.right x = b.right x := DFunLike.congr_fun hab ⟨x, hx⟩
      change a.right⁻¹ (b.right x) = x
      rw [← h1]
      exact a.right.symm_apply_apply x
    have h2 : (⟨(a⁻¹ * b).left, 1⟩ : G) ∈ H := by
      have h3 := H.mul_mem hg (H.inv_mem (hE _ hfix))
      rw [← sd_mul_inv_right (a⁻¹ * b)]
      exact h3
    have h4 := hN _ h2
    have h5 : χ (a⁻¹ * b) = 1 := by
      change (((a⁻¹ * b).left (u N) : Qbarˣ) : Qbar) = 1
      rw [h4]; rfl
    have h6 : b = a * (a⁻¹ * b) := by group
    rw [h6, hχmul, h5, map_one, mul_one]
  let c : (E →ₐ[ℚ] Qbar) → Qbar := fun t =>
    if ht : ∃ h, h ∈ H ∧ r h = t then χ (Classical.choose ht) else 0
  have hc : ∀ h ∈ H, c (r h) = χ h := by
    intro h hh
    have ht : ∃ h', h' ∈ H ∧ r h' = r h := ⟨h, hh, rfl⟩
    change (if ht : ∃ h', h' ∈ H ∧ r h' = r h then χ (Classical.choose ht) else 0) = χ h
    rw [dif_pos ht]
    exact key _ (Classical.choose_spec ht).1 _ hh (Classical.choose_spec ht).2
  have hc0 : ∀ t, (¬ ∃ h, h ∈ H ∧ r h = t) → c t = 0 := fun t ht => dif_neg ht
  have hli : LinearIndependent Qbar
      (fun t : E →ₐ[ℚ] Qbar => ((t : E →* Qbar) : E → Qbar)) :=
    LinearIndependent.comp (linearIndependent_monoidHom E Qbar)
      (fun t : E →ₐ[ℚ] Qbar => (t : E →* Qbar))
      (fun x y hxy => by ext z; exact DFunLike.congr_fun hxy z)
  obtain ⟨θ, hθ⟩ : ∃ θ : E, ∑ t : E →ₐ[ℚ] Qbar, c t * t θ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 := (Fintype.linearIndependent_iff.mp hli) c (by
      funext θ
      simpa [Finset.sum_apply] using hcon θ)
    have h1 := h0 (r 1)
    rw [hc 1 H.one_mem] at h1
    exact hχne 1 h1
  refine ⟨(Units.mk0 _ hθ)⁻¹, fun h hh => ?_⟩
  set b : Qbar := ∑ t : E →ₐ[ℚ] Qbar, c t * t θ with hb
  have hsum : h.right b * χ h = b := by
    rw [hb, map_sum, Finset.sum_mul]
    let e : (E →ₐ[ℚ] Qbar) ≃ (E →ₐ[ℚ] Qbar) :=
      { toFun := fun t => ((h.right : Gal) : Qbar →ₐ[ℚ] Qbar).comp t
        invFun := fun t => ((h.right.symm : Gal) : Qbar →ₐ[ℚ] Qbar).comp t
        left_inv := fun t => by ext x; simp
        right_inv := fun t => by ext x; simp }
    refine Fintype.sum_equiv e _ _ (fun t => ?_)
    have he : (e t) θ = h.right (t θ) := rfl
    rw [map_mul, he]
    by_cases ht : ∃ h', h' ∈ H ∧ r h' = t
    · obtain ⟨h', hh', rfl⟩ := ht
      have h1 : e (r h') = r (h * h') := by ext x; rfl
      rw [h1, hc _ hh', hc _ (H.mul_mem hh hh'), hχmul]
      ring
    · have ht' : ¬ ∃ h', h' ∈ H ∧ r h' = e t := by
        rintro ⟨h', hh', hrt⟩
        apply ht
        refine ⟨h⁻¹ * h', H.mul_mem (H.inv_mem hh) hh', ?_⟩
        ext x
        have h2 : r h' x = h.right (t x) := by rw [hrt]; rfl
        change h.right⁻¹ (r h' x) = t x
        rw [h2]
        exact h.right.symm_apply_apply (t x)
      rw [hc0 _ ht, hc0 _ ht']
      simp
  apply Units.ext
  rw [Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  change h.right (b⁻¹) = b⁻¹ * χ h
  rw [map_inv₀]
  have hχ0 := hχne h
  have hb0 : b ≠ 0 := hθ
  have h7 : h.right b = b / χ h := by rw [eq_div_iff hχ0]; exact hsum
  rw [h7]
  field_simp

end OMA.P158896

namespace OMA.P158896

theorem rho_zero (ρ : ℚ → Qbarˣ) (hρ : ∀ a b, ρ (a + b) = ρ a * ρ b) : ρ 0 = 1 := by
  have h := hρ 0 0
  rw [add_zero] at h
  exact (mul_left_cancel (a := ρ 0) (by rw [mul_one]; exact h)).symm

theorem rho_nsmul (ρ : ℚ → Qbarˣ) (hρ : ∀ a b, ρ (a + b) = ρ a * ρ b) (n : ℕ) (a : ℚ) :
    ρ (n • a) = ρ a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, rho_zero ρ hρ]
  | succ k ih => rw [succ_nsmul, hρ, ih, pow_succ]

theorem exists_kummer (ρ : ℚ → Qbarˣ) (hρ : ∀ a b, ρ (a + b) = ρ a * ρ b) (σ : Gal)
    (hσ : Units.map (σ : Qbar →* Qbar) (ρ 1) = ρ 1) :
    ∃ t : Zhat1, ∀ q : ℚ, t (mkq q) = Units.map (σ : Qbar →* Qbar) (ρ q) / ρ q := by
  let ψ : ℚ →+ Additive Qbarˣ :=
    { toFun := fun q => Additive.ofMul (Units.map (σ : Qbar →* Qbar) (ρ q) / ρ q)
      map_zero' := by
        rw [rho_zero ρ hρ, map_one, div_one]; rfl
      map_add' := fun a b => by
        rw [hρ, map_mul, mul_div_mul_comm]; rfl }
  have hker : AddSubgroup.zmultiples (1 : ℚ) ≤ ψ.ker := by
    apply AddSubgroup.zmultiples_le_of_mem
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (Units.map (σ : Qbar →* Qbar) (ρ 1) / ρ 1) = 0
    rw [hσ, div_self']; rfl
  exact ⟨AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ ψ hker), fun q => rfl⟩

theorem gal_units_locConst (z : Qbarˣ) :
    IsLocallyConstant (fun σ : Gal => Units.map (σ : Qbar →* Qbar) z) :=
  IsLocallyConstant.desc _ (fun w : Qbarˣ => (w : Qbar)) (gal_eval_locConst (z : Qbar))
    Units.val_injective

theorem assemble (H : Subgroup G) (K : IntermediateField ℚ Qbar) (N : ℕ) (hN : 0 < N)
    (t : Gal → Zhat1)
    (hA : ∀ f : Zhat1, (⟨f, 1⟩ : G) ∈ H ↔ f (u N) = 1)
    (hK : ∀ h ∈ H, h.right ∈ K.fixingSubgroup)
    (ht_mem : ∀ σ ∈ K.fixingSubgroup, (⟨t σ, σ⟩ : G) ∈ H)
    (ht_mul : ∀ σ ∈ K.fixingSubgroup, ∀ τ ∈ K.fixingSubgroup,
      t (σ * τ) = t σ * galAct σ (t τ))
    (ht_cont : ∀ y : Multiplicative QmodZ,
      IsLocallyConstant (fun σ : K.fixingSubgroup => t (σ : Gal) y)) :
    ∃ e : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ₜ* H,
      ∀ x, ((e x : G)).right = (x.right : Gal) := by
  have hmem : ∀ x : Zhat1 ⋊[galActK K] K.fixingSubgroup,
      (⟨x.left ^ N * t x.right, x.right⟩ : G) ∈ H := by
    intro x
    rw [← sd_one_mul]
    refine H.mul_mem ((hA _).mpr ?_) (ht_mem _ x.right.2)
    rw [MonoidHom.pow_apply, ← map_pow, u_pow_self N hN, map_one]
  let e₀ : (Zhat1 ⋊[galActK K] K.fixingSubgroup) →* H :=
    MonoidHom.mk' (fun x => ⟨⟨x.left ^ N * t x.right, x.right⟩, hmem x⟩) (fun x y => by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · change (x.left * galAct (x.right : Gal) y.left) ^ N *
            t ((x.right : Gal) * (y.right : Gal)) =
          (x.left ^ N * t x.right) * galAct (x.right : Gal) (y.left ^ N * t y.right)
        rw [ht_mul _ x.right.2 _ y.right.2, mul_pow, map_mul, map_pow]
        exact mul_mul_mul_comm _ _ _ _
      · rfl)
  have he₀l : ∀ x, (e₀ x : G).left = x.left ^ N * t x.right := fun x => rfl
  have he₀r : ∀ x, (e₀ x : G).right = (x.right : Gal) := fun x => rfl
  have hinj : Function.Injective e₀ := by
    intro x y hxy
    have h1 : (e₀ x : G).left = (e₀ y : G).left := by rw [hxy]
    have h2 : (e₀ x : G).right = (e₀ y : G).right := by rw [hxy]
    rw [he₀r, he₀r] at h2
    rw [he₀l, he₀l] at h1
    have h3 : x.right = y.right := Subtype.ext h2
    rw [h3] at h1
    apply SemidirectProduct.ext
    · exact pow_injective_zhat N hN _ _ (mul_right_cancel h1)
    · exact h3
  have hsurj : Function.Surjective e₀ := by
    rintro ⟨h, hh⟩
    have hσ := hK h hh
    have h1 : (⟨h.left * (t h.right)⁻¹, 1⟩ : G) ∈ H := by
      rw [← sd_mul_inv_same h.left (t h.right) h.right]
      exact H.mul_mem hh (H.inv_mem (ht_mem _ hσ))
    obtain ⟨g, hg⟩ := exists_root N hN _ ((hA _).mp h1)
    refine ⟨⟨g, ⟨h.right, hσ⟩⟩, ?_⟩
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change g ^ N * t h.right = h.left
      rw [hg, inv_mul_cancel_right]
    · rfl
  have hcont : Continuous e₀ := by
    refine Continuous.subtype_mk ?_ _
    rw [sd_continuous_iff]
    constructor
    · rw [zhat_continuous_iff]
      intro y
      have h1 : IsLocallyConstant
          (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => x.left y) :=
        (zhat_eval_locConst y).comp_continuous (sd_continuous_left _)
      have h2 : IsLocallyConstant
          (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => t x.right y) :=
        (ht_cont y).comp_continuous (sd_continuous_right _)
      exact h1.comp₂ h2 (fun a b => a ^ N * b)
    · exact continuous_subtype_val.comp (sd_continuous_right _)
  let e₁ : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃* H :=
    MulEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  have he₁ : ∀ h : H, e₀ (e₁.symm h) = h := fun h => e₁.apply_symm_apply h
  have hr : ∀ h : H, ((e₁.symm h).right : Gal) = (h : G).right := by
    intro h
    rw [← he₀r, he₁ h]
  have hl : ∀ h : H, (e₁.symm h).left ^ N * t (h : G).right = (h : G).left := by
    intro h
    rw [← hr h, ← he₀l, he₁ h]
  have hcont_inv : Continuous e₁.symm := by
    rw [sd_continuous_iff]
    constructor
    · rw [zhat_continuous_iff]
      intro y
      obtain ⟨q, rfl⟩ := mkq_surj y
      have h1 : IsLocallyConstant (fun h : H => (h : G).left (mkq (q / N))) :=
        (zhat_eval_locConst _).comp_continuous
          ((sd_continuous_left _).comp continuous_subtype_val)
      have h2 : IsLocallyConstant (fun h : H => t (h : G).right (mkq (q / N))) := by
        have hc : Continuous (fun h : H => (⟨(h : G).right, hK _ h.2⟩ : K.fixingSubgroup)) :=
          ((sd_continuous_right _).comp continuous_subtype_val).subtype_mk _
        exact (ht_cont (mkq (q / N))).comp_continuous hc
      have h3 : (fun h : H => (e₁.symm h).left (mkq q)) =
          fun h : H => (h : G).left (mkq (q / N)) * (t (h : G).right (mkq (q / N)))⁻¹ := by
        funext h
        rw [← mkq_div_pow N hN q, map_pow, ← MonoidHom.pow_apply, eq_mul_inv_iff_mul_eq,
          ← MonoidHom.mul_apply, hl h]
      rw [h3]
      exact h1.comp₂ h2 (fun a b => a * b⁻¹)
    · refine continuous_induced_rng.mpr ?_
      have h4 : (Subtype.val ∘ fun h : H => (e₁.symm h).right) = fun h : H => (h : G).right :=
        funext hr
      rw [h4]
      exact (sd_continuous_right _).comp continuous_subtype_val
  exact ⟨{ e₁ with continuous_toFun := hcont, continuous_invFun := hcont_inv }, fun x => rfl⟩

end OMA.P158896

theorem OMA.solution : type_of% @OMA.S_mo_158896.main := by
  intro H hH
  obtain ⟨M, hM, E, hE, hME⟩ := OMA.P158896.open_subgroup_contains H hH
  let A : Subgroup Zhat1 := H.comap SemidirectProduct.inl
  have hAmem : ∀ f : Zhat1, f ∈ A ↔ (⟨f, 1⟩ : G) ∈ H := fun f => Iff.rfl
  obtain ⟨N, hN, hNA⟩ := OMA.P158896.exists_level A M hM
    (fun f hf => (hAmem f).mpr (hME f 1 hf (Subgroup.one_mem _)))
  have hA : ∀ f : Zhat1, (⟨f, 1⟩ : G) ∈ H ↔ f (OMA.P158896.u N) = 1 :=
    fun f => (hAmem f).symm.trans (hNA f)
  have hE1 : ∀ σ : OMA.P158896.Gal, σ ∈ E.fixingSubgroup → (⟨1, σ⟩ : G) ∈ H :=
    fun σ hσ => hME 1 σ rfl hσ
  obtain ⟨β, hβ⟩ := OMA.P158896.hilbert90 H N E hE1 (fun f hf => (hA f).mp hf)
  obtain ⟨ρ, hρ, hρN⟩ := OMA.P158896.exists_rho N hN β
  let S : Subgroup OMA.P158896.Gal := H.map SemidirectProduct.rightHom
  have hSmem : ∀ σ : OMA.P158896.Gal, σ ∈ S ↔ ∃ h ∈ H, h.right = σ := fun σ => Iff.rfl
  have hSopen : IsOpen (S : Set OMA.P158896.Gal) := by
    refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup) ?_ E.fixingSubgroup_isOpen
    intro σ hσ
    exact (hSmem σ).mpr ⟨⟨1, σ⟩, hE1 σ hσ, rfl⟩
  have hSclosed : IsClosed (S : Set OMA.P158896.Gal) := Subgroup.isClosed_of_isOpen S hSopen
  let K : IntermediateField ℚ Qbar := IntermediateField.fixedField S
  have hKS : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, hSclosed⟩
  have hKfin : FiniteDimensional ℚ K := by
    rw [← InfiniteGalois.isOpen_iff_finite, hKS]
    exact hSopen
  have hρ1 : ρ 1 = β ^ N := by
    have h1 : (1 : ℚ) = N • (N : ℚ)⁻¹ := by
      rw [nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hN.ne')]
    rw [h1, OMA.P158896.rho_nsmul ρ hρ, hρN]
  have hfix : ∀ h ∈ H, Units.map ((h.right : OMA.P158896.Gal) : Qbar →* Qbar) (ρ 1) = ρ 1 := by
    intro h hh
    rw [hρ1, map_pow, hβ h hh, mul_pow, ← map_pow, OMA.P158896.u_pow_self N hN, map_one, mul_one]
  have ht_ex : ∀ σ : OMA.P158896.Gal, ∃ t : Zhat1, σ ∈ S →
      ∀ q : ℚ, t (OMA.P158896.mkq q) = Units.map (σ : Qbar →* Qbar) (ρ q) / ρ q := by
    intro σ
    by_cases hσ : σ ∈ S
    · obtain ⟨h, hh, rfl⟩ := (hSmem σ).mp hσ
      obtain ⟨t, ht⟩ := OMA.P158896.exists_kummer ρ hρ h.right (hfix h hh)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => absurd h hσ⟩
  choose t ht using ht_ex
  have hK : ∀ h ∈ H, h.right ∈ K.fixingSubgroup := by
    intro h hh
    rw [hKS]
    exact (hSmem _).mpr ⟨h, hh, rfl⟩
  have ht_mem : ∀ σ ∈ K.fixingSubgroup, (⟨t σ, σ⟩ : G) ∈ H := by
    intro σ hσ
    rw [hKS] at hσ
    obtain ⟨h, hh, rfl⟩ := (hSmem σ).mp hσ
    have h1 : (t h.right * h.left⁻¹) (OMA.P158896.u N) = 1 := by
      rw [MonoidHom.mul_apply, MonoidHom.inv_apply, OMA.P158896.u, ht _ hσ, hρN, hβ h hh,
        mul_div_cancel_left, ← OMA.P158896.u, mul_inv_cancel]
    have h2 := H.mul_mem ((hA _).mpr h1) hh
    have h3 : (⟨t h.right * h.left⁻¹, 1⟩ : G) * h = ⟨t h.right, h.right⟩ := by
      rw [show h = (⟨h.left, h.right⟩ : G) from rfl, OMA.P158896.sd_one_mul,
        inv_mul_cancel_right]
    rw [← h3]
    exact h2
  have ht_mul : ∀ σ ∈ K.fixingSubgroup, ∀ τ ∈ K.fixingSubgroup,
      t (σ * τ) = t σ * galAct σ (t τ) := by
    intro σ hσ τ hτ
    have hστ := K.fixingSubgroup.mul_mem hσ hτ
    rw [hKS] at hσ hτ hστ
    refine MonoidHom.ext fun x => ?_
    obtain ⟨q, rfl⟩ := OMA.P158896.mkq_surj x
    rw [MonoidHom.mul_apply, OMA.P158896.galAct_apply, ht _ hστ, ht _ hσ, ht _ hτ, map_div]
    have h1 : Units.map ((σ * τ : OMA.P158896.Gal) : Qbar →* Qbar) (ρ q) =
        Units.map (σ : Qbar →* Qbar) (Units.map (τ : Qbar →* Qbar) (ρ q)) := rfl
    rw [h1, mul_comm, div_mul_div_cancel]
  have ht_cont : ∀ y : Multiplicative QmodZ,
      IsLocallyConstant (fun σ : K.fixingSubgroup => t (σ : OMA.P158896.Gal) y) := by
    intro y
    obtain ⟨q, rfl⟩ := OMA.P158896.mkq_surj y
    have h1 : (fun σ : K.fixingSubgroup => t (σ : OMA.P158896.Gal) (OMA.P158896.mkq q)) =
        fun σ : K.fixingSubgroup =>
          Units.map ((σ : OMA.P158896.Gal) : Qbar →* Qbar) (ρ q) / ρ q := by
      funext σ
      exact ht _ (hKS ▸ σ.2) q
    rw [h1]
    exact ((OMA.P158896.gal_units_locConst (ρ q)).comp_continuous continuous_subtype_val).comp
      (fun w => w / ρ q)
  obtain ⟨e, he⟩ := OMA.P158896.assemble H K N hN t hA hK ht_mem ht_mul ht_cont
  exact ⟨K, hKfin, e, he⟩
