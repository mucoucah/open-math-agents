import Mathlib

/-!
# The universal finite differential module of the Tate algebra

Source: https://mathoverflow.net/questions/56403

Let `k` be a complete non-archimedean valued field (for example `ℚ_[p]`) and let
`T_n = k⟨X_1, ..., X_n⟩` be the Tate algebra of power series `∑ a_I X^I` with `a_I → 0` as
`|I| → ∞`. For an `A`-algebra `B`, a universal finite differential module of `B` over `A` is a
finitely generated `B`-module `Ω` with an `A`-derivation `d : B → Ω` through which every
`A`-derivation `B → M` into a finitely generated `B`-module `M` factors via a (necessarily
unique) `B`-linear map `Ω → M`. The question asks to show that `Ω^f_{T_n/k}` is the free
`T_n`-module of rank `n` with basis `dX_1, ..., dX_n`, that is, `d f = ∑ (∂f/∂X_i) dX_i`.

Formalized statement: the map `T_n → T_n^n`, `f ↦ (∂f/∂X_1, ..., ∂f/∂X_n)` (formal partial
derivatives, which preserve `T_n`) is a universal finite differential module: for every
finitely generated `T_n`-module `M` (in any universe) and every `k`-derivation
`D : T_n → M` there is a unique `T_n`-linear map `φ : T_n^n → M` with
`D f = φ (∂f/∂X_1, ..., ∂f/∂X_n)` for all `f ∈ T_n`.

Conventions: `k` is a normed field with an ultrametric norm which is complete (the standard
setting for Tate algebras; the question writes archimedean, but for an archimedean norm the
series with coefficients tending to `0` do not form a ring). `T_n` is the `k`-subalgebra of
`MvPowerSeries (Fin n) k` of series restricted with respect to the radii `1`, i.e.
Mathlib's `MvPowerSeries.IsRestricted (fun _ => 1)`: `‖a_I‖ → 0` along the cofinite filter
on multi-indices. Partial derivatives are Mathlib's `MvPowerSeries.pderiv`. A `k`-derivation
into `M` uses compatible `k`- and `T_n`-module structures on `M` (`IsScalarTower`).
-/

namespace OMA.S_mo_56403

open MvPowerSeries Filter Topology

universe u v

variable (k : Type u) [NormedField k] [IsUltrametricDist k]

/-- The Tate algebra `k⟨X_1, ..., X_n⟩`: power series whose coefficients tend to `0`. -/
noncomputable def Tate (n : ℕ) : Subalgebra k (MvPowerSeries (Fin n) k) where
  carrier := {f | IsRestricted (fun _ : Fin n => (1 : ℝ)) f}
  zero_mem' := isRestricted_zero _
  one_mem' := isRestricted_one _
  add_mem' := isRestricted.add _
  mul_mem' := isRestricted.mul _
  algebraMap_mem' := fun a => isRestricted_C _ a

/-- The formal partial derivative `∂/∂X_i`, as a map from the Tate algebra to itself. -/
noncomputable def pd {n : ℕ} (i : Fin n) (f : Tate k n) : Tate k n :=
  ⟨pderiv k i (f : MvPowerSeries (Fin n) k), by
    have hf := f.2
    change IsRestricted _ _ at hf
    change IsRestricted _ _
    simp only [IsRestricted, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at hf ⊢
    have hinj : Function.Injective (fun t : Fin n →₀ ℕ => t + Finsupp.single i 1) :=
      fun a b h => add_right_cancel h
    have h2 := hf.comp hinj.tendsto_cofinite
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h2
    rw [coeff_pderiv, norm_mul]
    have h1 : ‖((t i : k) + 1)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one k (t i + 1)
      simpa using this
    calc ‖coeff (t + Finsupp.single i 1) (f : MvPowerSeries (Fin n) k)‖ * ‖((t i : k) + 1)‖
        ≤ ‖coeff (t + Finsupp.single i 1) (f : MvPowerSeries (Fin n) k)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := mul_one _⟩

theorem main : ∀ (k : Type u) [NormedField k] [IsUltrametricDist k] [CompleteSpace k] (n : ℕ)
    (M : Type v) [AddCommGroup M] [Module (Tate k n) M] [Module.Finite (Tate k n) M]
    [Module k M] [IsScalarTower k (Tate k n) M] (D : Derivation k (Tate k n) M),
    ∃! φ : (Fin n → Tate k n) →ₗ[Tate k n] M, ∀ f : Tate k n, D f = φ (fun i => pd k i f) := by
  sorry

end OMA.S_mo_56403
