import OMAStatements.S_wp_finite_lattice_representation_problem

-- Problem: Finite lattice representation problem
-- Upstream: formal-conjectures statements/wp-finite-lattice-representation-problem.lean:0 (declaration OMA.S_wp_finite_lattice_representation_problem.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- PARTIAL (one gap left, see subgroup_interval_core). Proved here: for a finite group G and a
-- subgroup D, the subgroups above D form the congruence lattice of the finite algebra G / D with
-- all left translations as unary operations (representable_of_subgroup_interval).

open OMA.S_wp_finite_lattice_representation_problem

namespace OMA.FLRPAux

variable {G : Type} [Group G]

/-- Unary translation operations on the coset space. -/
def tOp (D : Subgroup G) (g : G) (x : Fin 1 → G ⧸ D) : G ⧸ D := g • x 0

theorem isCongruence_iff (D : Subgroup G) (r : Setoid (G ⧸ D)) :
    IsCongruence (fun _ : G => 1) (tOp D) r ↔
      ∀ (g : G) (x y : G ⧸ D), r x y → r (g • x) (g • y) := by
  constructor
  · intro h g x y hxy
    exact h g (fun _ => x) (fun _ => y) (fun _ => hxy)
  · intro h g x y hxy
    exact h g (x 0) (y 0) (hxy 0)

/-- The congruence attached to a subgroup above `D`: the kernel of `G ⧸ D → G ⧸ H`. -/
def congOf {D H : Subgroup G} (h : D ≤ H) : Setoid (G ⧸ D) where
  r x y := Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h y
  iseqv := ⟨fun _ => rfl, fun h1 => h1.symm, fun h1 h2 => h1.trans h2⟩

theorem qmap_smul {D H : Subgroup G} (h : D ≤ H) (g : G) (x : G ⧸ D) :
    Subgroup.quotientMapOfLE h (g • x) = g • Subgroup.quotientMapOfLE h x := by
  refine QuotientGroup.induction_on x (fun a => ?_)
  rfl

theorem congOf_compat {D H : Subgroup G} (h : D ≤ H) (g : G) (x y : G ⧸ D)
    (hxy : congOf h x y) : congOf h (g • x) (g • y) := by
  have h1 : Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h y := hxy
  show Subgroup.quotientMapOfLE h (g • x) = Subgroup.quotientMapOfLE h (g • y)
  rw [qmap_smul, qmap_smul, h1]

/-- The subgroup attached to a translation-invariant equivalence relation on `G ⧸ D`. -/
def subOf (D : Subgroup G) (r : Setoid (G ⧸ D))
    (hr : ∀ (g : G) (x y : G ⧸ D), r x y → r (g • x) (g • y)) : Subgroup G where
  carrier := {g | r (QuotientGroup.mk g : G ⧸ D) (QuotientGroup.mk 1 : G ⧸ D)}
  one_mem' := r.iseqv.refl _
  mul_mem' := by
    intro a b ha hb
    have h2 : r (QuotientGroup.mk (a * b) : G ⧸ D) (QuotientGroup.mk (a * 1) : G ⧸ D) :=
      hr a (QuotientGroup.mk b) (QuotientGroup.mk 1) hb
    rw [mul_one] at h2
    exact r.iseqv.trans h2 ha
  inv_mem' := by
    intro a ha
    have h2 : r (QuotientGroup.mk (a⁻¹ * a) : G ⧸ D) (QuotientGroup.mk (a⁻¹ * 1) : G ⧸ D) :=
      hr a⁻¹ (QuotientGroup.mk a) (QuotientGroup.mk 1) ha
    rw [inv_mul_cancel, mul_one] at h2
    exact r.iseqv.symm h2

theorem mem_subOf (D : Subgroup G) (r : Setoid (G ⧸ D))
    (hr : ∀ (g : G) (x y : G ⧸ D), r x y → r (g • x) (g • y)) (g : G) :
    g ∈ subOf D r hr ↔ r (QuotientGroup.mk g : G ⧸ D) (QuotientGroup.mk 1 : G ⧸ D) :=
  Iff.rfl

theorem le_subOf (D : Subgroup G) (r : Setoid (G ⧸ D))
    (hr : ∀ (g : G) (x y : G ⧸ D), r x y → r (g • x) (g • y)) : D ≤ subOf D r hr := by
  intro g hg
  rw [mem_subOf]
  have h1 : (QuotientGroup.mk g : G ⧸ D) = QuotientGroup.mk 1 := by
    rw [QuotientGroup.eq]
    simpa using hg
  rw [h1]

theorem congOf_mk_iff {D H : Subgroup G} (h : D ≤ H) (a b : G) :
    congOf h (QuotientGroup.mk a : G ⧸ D) (QuotientGroup.mk b : G ⧸ D) ↔ a⁻¹ * b ∈ H := by
  show (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b ↔ a⁻¹ * b ∈ H
  rw [QuotientGroup.eq]

theorem subOf_congOf {D H : Subgroup G} (h : D ≤ H)
    (hr : ∀ (g : G) (x y : G ⧸ D), congOf h x y → congOf h (g • x) (g • y)) :
    subOf D (congOf h) hr = H := by
  ext g
  rw [mem_subOf, congOf_mk_iff]
  simp

theorem congOf_subOf (D : Subgroup G) (r : Setoid (G ⧸ D))
    (hr : ∀ (g : G) (x y : G ⧸ D), r x y → r (g • x) (g • y)) :
    congOf (le_subOf D r hr) = r := by
  refine Setoid.ext (fun x y => ?_)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  show congOf (le_subOf D r hr) (QuotientGroup.mk a : G ⧸ D) (QuotientGroup.mk b : G ⧸ D) ↔
    r (QuotientGroup.mk a : G ⧸ D) (QuotientGroup.mk b : G ⧸ D)
  rw [congOf_mk_iff, mem_subOf]
  constructor
  · intro h1
    have h2 : r (QuotientGroup.mk (a * (a⁻¹ * b)) : G ⧸ D) (QuotientGroup.mk (a * 1) : G ⧸ D) :=
      hr a (QuotientGroup.mk (a⁻¹ * b)) (QuotientGroup.mk 1) h1
    rw [mul_inv_cancel_left, mul_one] at h2
    exact r.iseqv.symm h2
  · intro h1
    have h2 : r (QuotientGroup.mk (a⁻¹ * a) : G ⧸ D) (QuotientGroup.mk (a⁻¹ * b) : G ⧸ D) :=
      hr a⁻¹ (QuotientGroup.mk a) (QuotientGroup.mk b) h1
    rw [inv_mul_cancel] at h2
    exact r.iseqv.symm h2

/-- Subgroups above `D` correspond to congruences of the `G`-set `G ⧸ D`. -/
def intervalEquiv (D : Subgroup G) :
    Set.Ici D ≃ {r : Setoid (G ⧸ D) // IsCongruence (fun _ : G => 1) (tOp D) r} where
  toFun H := ⟨congOf (Set.mem_Ici.mp H.2),
    (isCongruence_iff D _).mpr (congOf_compat (Set.mem_Ici.mp H.2))⟩
  invFun r := ⟨subOf D r.1 ((isCongruence_iff D r.1).mp r.2),
    Set.mem_Ici.mpr (le_subOf D r.1 _)⟩
  left_inv H := Subtype.ext (subOf_congOf (Set.mem_Ici.mp H.2)
    (congOf_compat (Set.mem_Ici.mp H.2)))
  right_inv r := Subtype.ext (congOf_subOf D r.1 ((isCongruence_iff D r.1).mp r.2))

theorem intervalEquiv_mono (D : Subgroup G) : Monotone (intervalEquiv D) := by
  intro H H' hHH' x y hxy
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have h1 : a⁻¹ * b ∈ (H : Subgroup G) := (congOf_mk_iff (Set.mem_Ici.mp H.2) a b).mp hxy
  exact (congOf_mk_iff (Set.mem_Ici.mp H'.2) a b).mpr (hHH' h1)

theorem intervalEquiv_symm_mono (D : Subgroup G) : Monotone (intervalEquiv D).symm := by
  intro r r' hrr' g hg
  have h1 : r.1 (QuotientGroup.mk g : G ⧸ D) (QuotientGroup.mk 1 : G ⧸ D) := hg
  have h2 : r'.1 (QuotientGroup.mk g : G ⧸ D) (QuotientGroup.mk 1 : G ⧸ D) := hrr' h1
  exact h2

/-- Classical fact: an upper interval of the subgroup lattice of a finite group is the congruence
lattice of a finite algebra (the coset space with all left translations as unary operations). -/
theorem representable_of_subgroup_interval (L : Type) [Lattice L] (G : Type) [Group G] [Finite G]
    (D : Subgroup G) (e : L ≃o Set.Ici D) :
    ∃ (A : Type) (_ : Finite A) (ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → A) → A),
      Nonempty (L ≃o {r : Setoid A // IsCongruence ar op r}) :=
  ⟨G ⧸ D, Finite.of_surjective (QuotientGroup.mk : G → G ⧸ D) QuotientGroup.mk_surjective,
    G, fun _ => 1, tOp D,
    ⟨e.trans ((intervalEquiv D).toOrderIso (intervalEquiv_mono D) (intervalEquiv_symm_mono D))⟩⟩

/-- Remaining gap (Palfy-Pudlak form of the problem): every finite nonempty lattice is an upper
interval of the subgroup lattice of a finite group. STATUS: open since 1980; the OpenAI manuscripts
of 24 Sep 2026 (openai/math, unrefereed, not formalized) claim this is FALSE. -/
theorem subgroup_interval_core (L : Type) [Lattice L] [Finite L] [Nonempty L] :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (D : Subgroup G), Nonempty (L ≃o Set.Ici D) := by
  sorry

end OMA.FLRPAux

theorem OMA.solution : type_of% @OMA.S_wp_finite_lattice_representation_problem.main := by
  intro L _ _ _
  obtain ⟨G, instG, instF, D, ⟨e⟩⟩ := OMA.FLRPAux.subgroup_interval_core L
  exact OMA.FLRPAux.representable_of_subgroup_interval L G D e
