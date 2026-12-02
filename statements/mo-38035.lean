import Mathlib

/-!
# Is `A` a direct summand of `A # H # H^*` as an `A`-bimodule?

Source: https://mathoverflow.net/questions/38035

Let `K` be an algebraically closed field, `H` a finite dimensional semisimple and cosemisimple
Hopf algebra over `K`, and `A` a finite dimensional (left) `H`-module algebra. The question asks
whether `A` is a direct summand of the double smash product `A # H # H^*` as an `A`-bimodule.

Conventions.
* The `H`-module algebra structure is a `K`-bilinear action `act : H → A → A` with
  `1 • a = a`, `(h * k) • a = h • (k • a)`, `h • 1 = ε(h) 1` and
  `h • (a * b) = Σ (h₁ • a) * (h₂ • b)` (Sweedler notation for `Δ h = Σ h₁ ⊗ h₂`).
* Semisimple means `IsSemisimpleRing H`; cosemisimple means that the dual algebra `H^*`
  (the linear forms `H →ₗ[K] K` with the convolution product of Mathlib, type
  `WithConv (H →ₗ[K] K)`) is a semisimple ring, the standard definition for finite dimensional
  Hopf algebras.
* The smash product `B # L` of an `L`-module algebra `B` is the vector space `B ⊗ L` with product
  `(b # l) (b' # l') = Σ b (l₁ • b') # l₂ l'`; this is `smashMul` below, built from the
  multiplications, the comultiplication of `L` and the action.
* `A # H` is the smash product for the given action. The dual `H^*` is the Hopf algebra with the
  convolution product and the comultiplication `Δ f = Σ f₁ ⊗ f₂`, `f (h k) = Σ f₁ h * f₂ k`;
  it acts on `A # H` by the standard dual action `f • (a # h) = Σ a # h₁ f(h₂)`, and
  `A # H # H^* = (A # H) # H^*` is the smash product for this action (as in the
  Blattner-Montgomery duality theorem).
* `A` sits in `A # H # H^*` as the subalgebra `a ↦ a # 1 # ε` (here `ε` is the unit of `H^*`),
  and `A # H # H^*` is an `A`-bimodule by multiplication through this embedding.
* `A` is a direct summand as an `A`-bimodule when there are `A`-bimodule maps
  `i : A → A # H # H^*` and `p : A # H # H^* → A` with `p ∘ i = id`. They are taken
  `K`-linear, which is automatic for additive bimodule maps since `K` acts through `K · 1 ⊆ A`.
-/

namespace OMA.S_mo_38035

open TensorProduct

universe u v w

variable {K : Type u} [Field K]

/-- The smash product multiplication on `B ⊗ L`, uncurried:
`(b ⊗ l) ⊗ (b' ⊗ l') ↦ Σ (b * (l₁ • b')) ⊗ (l₂ * l')`, where `μB`, `μL` are the
multiplications, `ΔL` is the comultiplication of `L` and `act` is the action `l ⊗ b ↦ l • b`. -/
noncomputable def smashMul {B L : Type*} [AddCommGroup B] [Module K B] [AddCommGroup L]
    [Module K L] (μB : B ⊗[K] B →ₗ[K] B) (μL : L ⊗[K] L →ₗ[K] L) (ΔL : L →ₗ[K] L ⊗[K] L)
    (act : L ⊗[K] B →ₗ[K] B) : (B ⊗[K] L) ⊗[K] (B ⊗[K] L) →ₗ[K] B ⊗[K] L :=
  -- `((b ⊗ (l₁ ⊗ b')) ⊗ (l₂ ⊗ l')) ↦ (b * (l₁ • b')) ⊗ (l₂ * l')`
  map μB LinearMap.id ∘ₗ map (map LinearMap.id act) μL ∘ₗ
  -- `((b ⊗ l₁) ⊗ b') ⊗ (l₂ ⊗ l') ↦ (b ⊗ (l₁ ⊗ b')) ⊗ (l₂ ⊗ l')`
  map (TensorProduct.assoc K B L B).toLinearMap LinearMap.id ∘ₗ
  -- `((b ⊗ l₁) ⊗ l₂) ⊗ (b' ⊗ l') ↦ ((b ⊗ l₁) ⊗ b') ⊗ (l₂ ⊗ l')`
  (TensorProduct.tensorTensorTensorComm K (B ⊗[K] L) L B L).toLinearMap ∘ₗ
  -- `(b ⊗ (l₁ ⊗ l₂)) ⊗ (b' ⊗ l') ↦ ((b ⊗ l₁) ⊗ l₂) ⊗ (b' ⊗ l')`
  map (TensorProduct.assoc K B L L).symm.toLinearMap LinearMap.id ∘ₗ
  -- `(b ⊗ l) ⊗ (b' ⊗ l') ↦ (b ⊗ Δ l) ⊗ (b' ⊗ l')`
  map (map LinearMap.id ΔL) LinearMap.id

variable {H : Type v} [Ring H] [HopfAlgebra K H]
variable {A : Type w} [Ring A] [Algebra K A]

/-- `act` makes `A` a (left) `H`-module algebra. -/
def IsModuleAlgebra (act : H →ₗ[K] A →ₗ[K] A) : Prop :=
  (∀ a : A, act 1 a = a) ∧
  (∀ (h k : H) (a : A), act (h * k) a = act h (act k a)) ∧
  (∀ h : H, act h 1 = Coalgebra.counit (R := K) h • (1 : A)) ∧
  (∀ (h : H) (a b : A), act h (a * b) =
    TensorProduct.lift ((LinearMap.mul K A).compl₁₂ (act.flip a) (act.flip b))
      (Coalgebra.comul (R := K) h))

/-- The multiplication of the smash product `A # H` on `A ⊗ H`. -/
noncomputable def smashAH (act : H →ₗ[K] A →ₗ[K] A) :
    (A ⊗[K] H) ⊗[K] (A ⊗[K] H) →ₗ[K] A ⊗[K] H :=
  smashMul (LinearMap.mul' K A) (LinearMap.mul' K H) Coalgebra.comul (TensorProduct.lift act)

/-- The comultiplication of the dual Hopf algebra `H^*`: `Δ f = Σ f₁ ⊗ f₂` with
`f (h * k) = Σ f₁ h * f₂ k`. -/
noncomputable def dualComul [FiniteDimensional K H] :
    WithConv (H →ₗ[K] K) →ₗ[K] WithConv (H →ₗ[K] K) ⊗[K] WithConv (H →ₗ[K] K) :=
  map (WithConv.linearEquiv (R := K) (A := H →ₗ[K] K)).symm.toLinearMap
      (WithConv.linearEquiv (R := K) (A := H →ₗ[K] K)).symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv K H H).symm.toLinearMap ∘ₗ
    (LinearMap.mul' K H).dualMap ∘ₗ (WithConv.linearEquiv (R := K) (A := H →ₗ[K] K)).toLinearMap

/-- The dual action of `H^*` on `A # H`: `f • (a ⊗ h) = Σ a ⊗ h₁ f(h₂)`. -/
noncomputable def dualAct :
    WithConv (H →ₗ[K] K) →ₗ[K] (A ⊗[K] H) →ₗ[K] (A ⊗[K] H) :=
  LinearMap.mk₂ K
    (fun f x => LinearMap.lTensor A
      ((TensorProduct.rid K H).toLinearMap ∘ₗ LinearMap.lTensor H f.ofConv ∘ₗ Coalgebra.comul) x)
    (by intros; simp [LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.add_comp])
    (by intros; simp [LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.smul_comp])
    (by intros; simp)
    (by intros; simp)

/-- The multiplication of the double smash product `A # H # H^* = (A # H) # H^*`. -/
noncomputable def smashAHH [FiniteDimensional K H] (act : H →ₗ[K] A →ₗ[K] A) :
    ((A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K)) ⊗[K] ((A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K)) →ₗ[K]
      (A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K) :=
  smashMul (smashAH act) (LinearMap.mul' K (WithConv (H →ₗ[K] K))) dualComul
    (TensorProduct.lift dualAct)

/-- The embedding `a ↦ a # 1 # ε` of `A` into `A # H # H^*`. -/
noncomputable def embed (a : A) : (A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K) :=
  (a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : WithConv (H →ₗ[K] K))

/-- `A` is a direct summand of `A # H # H^*` as an `A`-bimodule. -/
def IsBimoduleSummand [FiniteDimensional K H] (act : H →ₗ[K] A →ₗ[K] A) : Prop :=
  ∃ (i : A →ₗ[K] (A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K))
    (p : (A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K) →ₗ[K] A),
    (∀ a : A, p (i a) = a) ∧
    (∀ a b : A, i (a * b) = smashAHH act (embed a ⊗ₜ[K] i b) ∧
      i (b * a) = smashAHH act (i b ⊗ₜ[K] embed a)) ∧
    (∀ (a : A) (x : (A ⊗[K] H) ⊗[K] WithConv (H →ₗ[K] K)),
      p (smashAHH act (embed a ⊗ₜ[K] x)) = a * p x ∧
      p (smashAHH act (x ⊗ₜ[K] embed a)) = p x * a)

theorem main : ∀ (K : Type u) (H : Type v) (A : Type w) [Field K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [IsSemisimpleRing (WithConv (H →ₗ[K] K))] [Ring A] [Algebra K A] [FiniteDimensional K A]
    (act : H →ₗ[K] A →ₗ[K] A), IsModuleAlgebra act → IsBimoduleSummand act := by
  sorry

end OMA.S_mo_38035
