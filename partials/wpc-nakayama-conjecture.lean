import OMAStatements.S_wpc_nakayama_conjecture
-- Problem: Nakayama conjecture
-- Upstream: formal-conjectures statements/wpc-nakayama-conjecture.lean:0 (declaration OMA.S_wpc_nakayama_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- CREDIT: the open core lemma tachikawa_core below is, verbatim, the statement
-- OAI.Tachikawa.Counterexample of openai/math (OpenAI, Apache-2.0, https://github.com/openai/math,
-- lean/ComparatorChallenges/Tachikawa.lean; paper: A counterexample to Tachikawas second conjecture,
-- 23 September 2026). Its Lean proof (lean/OAI/RingTheory/Tachikawa, 1.26 MB) is NOT ported here.
-- Everything else in this file is our own bridge (Mueller): for a symmetric algebra L and a module M
-- with vanishing positive self-extensions, the endomorphism ring of L x M has a coresolution of its
-- regular module by projective-injective modules, and it is self-injective only if M is projective.

namespace OMA.NakBridge

open CategoryTheory

/-- Verbatim from openai/math: the base field of the Tachikawa counterexample. -/
abbrev kT := FractionRing (MvPolynomial (Fin 3) (ZMod 2))

/-- Verbatim from openai/math: symmetric algebra, given by a symmetrizing isomorphism. -/
def SymmetricOver (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ e : A ≃ₗ[K] Module.Dual K A,
    (∀ a b c : A, e (a * b) c = e b (c * a)) ∧
    (∀ a b c : A, e (a * b) c = e a (b * c))

/-- Verbatim from openai/math: OAI.Tachikawa.Counterexample. -/
def TachikawaCounterexample : Prop :=
  ∃ (A : Type) (rA : Ring A),
    letI := rA
    ∃ (aA : Algebra kT A),
      letI := aA
      Module.Finite kT A ∧ SymmetricOver kT A ∧
      ∃ (M : Type) (gM : AddCommGroup M),
        letI := gM
        ∃ (mA : Module A M) (mk : Module kT M),
          letI := mA
          letI := mk
          IsScalarTower kT A M ∧ Module.Finite kT M ∧
          ¬ Module.Projective A M ∧
          ∀ n : ℕ, 0 < n →
            Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) n)

/-- OPEN CORE (not proved here): the OpenAI Tachikawa counterexample. -/
theorem tachikawa_core : TachikawaCounterexample := by
  sorry

/-! ### Part I: from abstract Ext vanishing to an explicit Hom-exact free resolution -/

/-- Long exact sequence step: for a surjection `p` from a projective module onto `K`, if all positive
Ext groups from `K` to `Y` vanish, then maps from the kernel to `Y` extend, and all positive Ext
groups from the kernel to `Y` vanish. -/
theorem ext_step (L : Type) [Ring L] (P K Y : Type) [AddCommGroup P] [Module L P]
    [Module.Projective L P] [AddCommGroup K] [Module L K] [AddCommGroup Y] [Module L Y]
    (p : P →ₗ[L] K) (hp : Function.Surjective p)
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L K) (ModuleCat.of L Y) n)) :
    (∀ φ : LinearMap.ker p →ₗ[L] Y, ∃ ψ : P →ₗ[L] Y, ∀ x : LinearMap.ker p, ψ x = φ x) ∧
    (∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L (LinearMap.ker p)) (ModuleCat.of L Y) n)) := by
  have hS := LinearMap.shortExact_shortComplexKer hp
  refine ⟨fun φ => ?_, fun n hn => ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of L Y)
      (Abelian.Ext.mk₀ (ModuleCat.ofHom φ)) (rfl : 1 + 0 = 1)
      (by have := hExt 1 one_pos; exact Subsingleton.elim _ _)
    obtain ⟨ψ', rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₂
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
    have h2 := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
    refine ⟨ψ'.hom, fun x => ?_⟩
    have h3 := congrArg (fun h => h.hom x) h2
    simpa using h3
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine subsingleton_of_forall_eq 0 (fun x₁ => ?_)
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS (ModuleCat.of L Y)
      x₁ (rfl : 1 + (m + 1) = 1 + (m + 1))
      (by have := hExt (1 + (m + 1)) (by omega); exact Subsingleton.elim _ _)
    rw [← hx₂, Abelian.Ext.eq_zero_of_projective x₂, Abelian.Ext.comp_zero]

/-- Positive Ext groups out of `L × M` vanish if those out of `M` do. -/
theorem ext_prod (L M Y : Type) [Ring L] [AddCommGroup M] [Module L M]
    [AddCommGroup Y] [Module L Y]
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L M) (ModuleCat.of L Y) n)) :
    ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L (L × M)) (ModuleCat.of L Y) n) := by
  intro n hn
  let S : ShortComplex (ModuleCat.{0} L) := ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.inl L L M)) (ModuleCat.ofHom (LinearMap.snd L L M))
    (by ext; simp)
  have hS : S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      constructor
      · intro hx
        refine ⟨x.1, ?_⟩
        ext
        · rfl
        · exact hx.symm
      · rintro ⟨y, rfl⟩
        rfl
    · intro a b h
      exact congrArg Prod.fst h
    · intro y
      exact ⟨(0, y), rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine subsingleton_of_forall_eq 0 (fun x₂ => ?_)
  have : Projective S.X₁ := by
    change Projective (ModuleCat.of L L)
    infer_instance
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.contravariant_sequence_exact₂ hS (ModuleCat.of L Y) x₂
    (by rw [Abelian.Ext.eq_zero_of_projective ((Abelian.Ext.mk₀ S.f).comp x₂ _)])
  have := hExt (m + 1) (by omega)
  rw [← hx₃, Subsingleton.elim x₃ 0, Abelian.Ext.comp_zero]

/-- Maps killing `range f = ker g` factor through a surjection `g`. -/
theorem hom_ext_surj (L : Type) [Ring L] {P Q R Y : Type} [AddCommGroup P] [Module L P]
    [AddCommGroup Q] [Module L Q] [AddCommGroup R] [Module L R] [AddCommGroup Y] [Module L Y]
    (f : P →ₗ[L] Q) (g : Q →ₗ[L] R) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    ∀ φ : Q →ₗ[L] Y, φ ∘ₗ f = 0 → ∃ ψ : R →ₗ[L] Y, ψ ∘ₗ g = φ := by
  intro φ hφ
  have hle : LinearMap.ker g ≤ LinearMap.ker φ := by
    intro x hx
    rw [← hfg] at hx
    obtain ⟨p, rfl⟩ := hx
    exact LinearMap.congr_fun hφ p
  refine ⟨((LinearMap.ker g).liftQ φ hle).comp
    (g.quotKerEquivOfSurjective hg).symm.toLinearMap, ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hx : (g.quotKerEquivOfSurjective hg).symm (g x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [hx]; rfl

/-- Good states for the inductive construction of the resolution. -/
def GoodSt (L : Type) [Ring L] (Y : Type) [AddCommGroup Y] [Module L Y]
    (σ : Σ n : ℕ, Submodule L (Fin n → L)) : Prop :=
  (∀ φ₀ : σ.2 →ₗ[L] Y, ∃ ψ : (Fin σ.1 → L) →ₗ[L] Y, ∀ x : σ.2, ψ x = φ₀ x) ∧
    (∀ m : ℕ, 0 < m → Subsingleton (Abelian.Ext (ModuleCat.of L σ.2) (ModuleCat.of L Y) m))

/-- A finitely generated module over a noetherian ring with vanishing positive Ext groups into `Y`
has a resolution by finite free modules that stays exact after applying `Hom(-, Y)`. -/
theorem hom_exact_resolution (L : Type) [Ring L] [IsNoetherianRing L]
    (X Y : Type) [AddCommGroup X] [Module L X] [Module.Finite L X] [AddCommGroup Y] [Module L Y]
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L X) (ModuleCat.of L Y) n)) :
    ∃ (N : ℕ → ℕ) (ε : (Fin (N 0) → L) →ₗ[L] X)
      (δ : ∀ n, (Fin (N (n + 1)) → L) →ₗ[L] (Fin (N n) → L)),
      Function.Surjective ε ∧ LinearMap.range (δ 0) = LinearMap.ker ε ∧
      (∀ n, LinearMap.range (δ (n + 1)) = LinearMap.ker (δ n)) ∧
      (∀ n (φ : (Fin (N (n + 1)) → L) →ₗ[L] Y), φ ∘ₗ δ (n + 1) = 0 →
        ∃ ψ : (Fin (N n) → L) →ₗ[L] Y, ψ ∘ₗ δ n = φ) := by
  obtain ⟨n₀, ε, hε⟩ := Module.Finite.exists_fin' (R := L) (M := X)
  have STEP : ∀ σ : {σ : Σ n : ℕ, Submodule L (Fin n → L) // GoodSt L Y σ},
      ∃ σ' : {σ : Σ n : ℕ, Submodule L (Fin n → L) // GoodSt L Y σ},
      ∃ δ : (Fin σ'.1.1 → L) →ₗ[L] (Fin σ.1.1 → L),
        LinearMap.range δ = σ.1.2 ∧ LinearMap.ker δ = σ'.1.2 := by
    rintro ⟨⟨n, K⟩, hK⟩
    obtain ⟨n', q, hq⟩ := Module.Finite.exists_fin' (R := L) (M := K)
    refine ⟨⟨⟨n', LinearMap.ker q⟩, ext_step L (Fin n' → L) K Y q hq hK.2⟩,
      K.subtype ∘ₗ q, ?_, ?_⟩
    · show LinearMap.range (K.subtype ∘ₗ q) = K
      rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hq, Submodule.map_top,
        Submodule.range_subtype]
    · show LinearMap.ker (K.subtype ∘ₗ q) = LinearMap.ker q
      rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
  choose step δ hrange hker using STEP
  let s₀ : {σ : Σ n : ℕ, Submodule L (Fin n → L) // GoodSt L Y σ} :=
    ⟨⟨n₀, LinearMap.ker ε⟩, ext_step L (Fin n₀ → L) X Y ε hε hExt⟩
  let s : ℕ → {σ : Σ n : ℕ, Submodule L (Fin n → L) // GoodSt L Y σ} :=
    fun i => Nat.rec s₀ (fun _ σ => step σ) i
  refine ⟨fun i => (s i).1.1, ε, fun i => δ (s i), hε, hrange (s 0),
    fun i => (hrange (s (i + 1))).trans (hker (s i)).symm, ?_⟩
  intro i φ hφ
  have hmem : ∀ x, δ (s i) x ∈ (s i).1.2 := fun x => hrange (s i) ▸ LinearMap.mem_range_self _ x
  let g := (δ (s i)).codRestrict (s i).1.2 hmem
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← hrange (s i)] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hfg : LinearMap.range (δ (s (i + 1))) = LinearMap.ker g := by
    rw [LinearMap.ker_codRestrict]
    exact (hrange (s (i + 1))).trans (hker (s i)).symm
  obtain ⟨φ₀, hφ₀⟩ := hom_ext_surj L (δ (s (i + 1))) g hg hfg φ hφ
  obtain ⟨ψ, hψ⟩ := (s i).2.1 φ₀
  refine ⟨ψ, LinearMap.ext fun x => ?_⟩
  rw [← hφ₀]
  exact hψ (g x)

/-! ### Part II: the symmetrizing form and the endomorphism ring of `L × M` -/

/-- The symmetrizing form: a nondegenerate functional through which every functional on a module
lifts to a module map into the algebra. -/
theorem sym_form (k L : Type) [Field k] [Ring L] [Algebra k L] (hsym : SymmetricOver k L) :
    ∃ t : L →ₗ[k] k,
      (∀ a : L, (∀ c : L, t (c * a) = 0) → a = 0) ∧
      ∀ (X : Type) [AddCommGroup X] [Module L X] [Module k X] [IsScalarTower k L X],
        ∃ S : (X →ₗ[k] k) →ₗ[k] (X →ₗ[L] L), ∀ F x, t (S F x) = F x := by
  obtain ⟨e, h1, h2⟩ := hsym
  have key : ∀ a c : L, e a c = e 1 (c * a) := by
    intro a c
    have := h1 a 1 c
    rw [mul_one] at this
    exact this
  have hinj : ∀ a b : L, (∀ c, e a c = e b c) → a = b := fun a b h =>
    e.injective (LinearMap.ext h)
  refine ⟨e 1, ?_, ?_⟩
  · intro a ha
    have : e a = 0 := LinearMap.ext fun c => by rw [key]; exact ha c
    exact e.map_eq_zero_iff.mp this
  · intro X _ _ _ _
    let sf : (X →ₗ[k] k) → X → L := fun F x =>
      e.symm (F ∘ₗ ((LinearMap.toSpanSingleton L X x).restrictScalars k))
    have hsf : ∀ F x c, e (sf F x) c = F (c • x) := by
      intro F x c; simp [sf]
    let S1 : (X →ₗ[k] k) → (X →ₗ[L] L) := fun F =>
      { toFun := sf F
        map_add' := fun x y => hinj _ _ fun c => by
          rw [map_add, LinearMap.add_apply, hsf, hsf, hsf, smul_add, map_add]
        map_smul' := fun b x => hinj _ _ fun c => by
          rw [RingHom.id_apply, smul_eq_mul, h1, hsf, hsf, mul_smul] }
    refine ⟨{ toFun := S1
              map_add' := fun F G => LinearMap.ext fun x => hinj _ _ fun c => ?_
              map_smul' := fun r F => LinearMap.ext fun x => hinj _ _ fun c => ?_ }, fun F x => ?_⟩
    · show e (sf (F + G) x) c = e (sf F x + sf G x) c
      rw [map_add, LinearMap.add_apply, hsf, hsf, hsf]; rfl
    · show e (sf (r • F) x) c = e (r • sf F x) c
      rw [map_smul, LinearMap.smul_apply, hsf, hsf]; rfl
    · show e 1 (sf F x) = F x
      rw [← one_mul (sf F x), ← key, hsf, one_smul]

/-- A symmetric algebra is self-injective. -/
theorem sym_injective (k L : Type) [Field k] [Ring L] [Algebra k L]
    (hsym : SymmetricOver k L) : Module.Injective L L := by
  obtain ⟨t, hnd, hS⟩ := sym_form k L hsym
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  letI : Module k X := Module.compHom X (algebraMap k L)
  haveI : IsScalarTower k L X := ⟨fun r a x => by
    change (r • a) • x = algebraMap k L r • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  letI : Module k Y := Module.compHom Y (algebraMap k L)
  haveI : IsScalarTower k L Y := ⟨fun r a x => by
    change (r • a) • x = algebraMap k L r • (a • x); rw [Algebra.smul_def, mul_smul]⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f.restrictScalars k)
    (LinearMap.ker_eq_bot.mpr hf)
  have hr' : ∀ x, r (f x) = x := fun x => by simpa using LinearMap.congr_fun hr x
  obtain ⟨S, hSt⟩ := hS Y
  let F : Y →ₗ[k] k := t ∘ₗ (g.restrictScalars k) ∘ₗ r
  refine ⟨S F, fun x => ?_⟩
  rw [← sub_eq_zero]
  apply hnd
  intro c
  have e1 : c * S F (f x) = S F (f (c • x)) := by rw [map_smul, map_smul, smul_eq_mul]
  have e2 : c * g x = g (c • x) := by rw [map_smul, smul_eq_mul]
  rw [mul_sub, e1, e2, map_sub, hSt]
  show t (g (r (f (c • x)))) - _ = 0
  rw [hr', sub_self]

/-- Precomposition with `f`, as a map of modules over the endomorphism ring of `L × M`. -/
def precomp (L M : Type) [Ring L] [AddCommGroup M] [Module L M] {P Q : Type}
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q] (f : P →ₗ[L] Q) :
    (Q →ₗ[L] (L × M)) →ₗ[Module.End L (L × M)] (P →ₗ[L] (L × M)) where
  toFun φ := φ.comp f
  map_add' _ _ := LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => rfl

theorem precomp_apply (L M : Type) [Ring L] [AddCommGroup M] [Module L M] {P Q : Type}
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q] (f : P →ₗ[L] Q)
    (φ : Q →ₗ[L] (L × M)) : precomp L M f φ = φ.comp f := rfl

/-- The endomorphism ring of `L × M` is finite-dimensional. -/
theorem gam_finite (k L M : Type) [Field k] [Ring L] [Algebra k L] [Module.Finite k L]
    [AddCommGroup M] [Module L M] [Module k M] [IsScalarTower k L M] [Module.Finite k M] :
    FiniteDimensional k (Module.End L (L × M)) := by
  exact FiniteDimensional.of_injective
    (LinearMap.restrictScalarsₗ k L (L × M) (L × M) k) (LinearMap.restrictScalars_injective k)

/-- `L × M` is projective over its endomorphism ring. -/
theorem G_projective (L M : Type) [Ring L] [AddCommGroup M] [Module L M] :
    Module.Projective (Module.End L (L × M)) (L × M) := by
  let i : (L × M) →ₗ[Module.End L (L × M)] Module.End L (L × M) :=
    { toFun := fun g => (LinearMap.fst L L M).smulRight g
      map_add' := fun a b => LinearMap.ext fun x => by simp
      map_smul' := fun γ g => LinearMap.ext fun x => by simp }
  let s : Module.End L (L × M) →ₗ[Module.End L (L × M)] (L × M) :=
    { toFun := fun γ => γ (1, 0)
      map_add' := fun a b => rfl
      map_smul' := fun a b => rfl }
  exact Module.Projective.of_split i s (LinearMap.ext fun g => by simp [i, s])

/-- `L × M` is injective over its endomorphism ring when `L` is symmetric. -/
theorem G_injective (k L M : Type) [Field k] [Ring L] [Algebra k L] [Module.Finite k L]
    (hsym : SymmetricOver k L) [AddCommGroup M] [Module L M] [Module k M] [IsScalarTower k L M]
    [Module.Finite k M] : Module.Injective (Module.End L (L × M)) (L × M) := by
  obtain ⟨t, hnd, hS⟩ := sym_form k L hsym
  obtain ⟨S, hSt⟩ := hS (L × M)
  have hU : ∀ s : (L × M) →ₗ[L] L, (∀ x, t (s x) = 0) → s = 0 := by
    intro s hs
    refine LinearMap.ext fun x => ?_
    show s x = 0
    apply hnd
    intro c
    rw [← smul_eq_mul, ← map_smul]
    exact hs _
  have hC : ∀ (φ : (L × M) →ₗ[k] k) (γ : Module.End L (L × M)),
      S (φ ∘ₗ γ.restrictScalars k) = (S φ) ∘ₗ γ := by
    intro φ γ
    rw [← sub_eq_zero]
    apply hU
    intro x
    show t (S (φ ∘ₗ γ.restrictScalars k) x - S φ (γ x)) = 0
    rw [map_sub, hSt, hSt]
    exact sub_self _
  let A : ((L × M) →ₗ[k] k) →ₗ[k] Module.End L (L × M) :=
    { toFun := fun φ => (LinearMap.inl L L M).comp (S φ)
      map_add' := fun φ ψ => LinearMap.ext fun x => by
        show (S (φ + ψ) x, (0 : M)) = (S φ x, (0 : M)) + (S ψ x, (0 : M))
        rw [map_add, LinearMap.add_apply, Prod.mk_add_mk, add_zero]
      map_smul' := fun r φ => LinearMap.ext fun x => by
        show (S (r • φ) x, (0 : M)) = r • (S φ x, (0 : M))
        rw [map_smul, LinearMap.smul_apply, Prod.smul_mk, smul_zero] }
  let τ : (L × M) →ₗ[k] k := t ∘ₗ LinearMap.fst k L M
  have hτA : ∀ φ x, τ (A φ x) = φ x := fun φ x => hSt φ x
  have hAγ : ∀ (φ : (L × M) →ₗ[k] k) (γ : Module.End L (L × M)),
      A (φ ∘ₗ γ.restrictScalars k) = A φ * γ := by
    intro φ γ
    show (LinearMap.inl L L M).comp (S (φ ∘ₗ γ.restrictScalars k)) = _
    rw [hC]
    rfl
  have hsep : ∀ u v : L × M, (∀ φ : (L × M) →ₗ[k] k, φ u = φ v) → u = v := fun u v H =>
    (Module.evalEquiv k (L × M)).injective (LinearMap.ext fun φ => by simpa using H φ)
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  letI : Module k X := Module.compHom X (algebraMap k (Module.End L (L × M)))
  haveI : IsScalarTower k (Module.End L (L × M)) X := ⟨fun r a x => by
    change (r • a) • x = algebraMap k (Module.End L (L × M)) r • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
  letI : Module k Y := Module.compHom Y (algebraMap k (Module.End L (L × M)))
  haveI : IsScalarTower k (Module.End L (L × M)) Y := ⟨fun r a x => by
    change (r • a) • x = algebraMap k (Module.End L (L × M)) r • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower k (Module.End L (L × M)) (L × M) := ⟨fun r a x => rfl⟩
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f.restrictScalars k)
    (LinearMap.ker_eq_bot.mpr hf)
  have hr' : ∀ x, r (f x) = x := fun x => by simpa using LinearMap.congr_fun hr x
  let Φ : Y → Module.Dual k (Module.Dual k (L × M)) := fun y =>
    τ ∘ₗ g.restrictScalars k ∘ₗ r ∘ₗ
      ((LinearMap.toSpanSingleton (Module.End L (L × M)) Y y).restrictScalars k) ∘ₗ A
  let H : Y → L × M := fun y => (Module.evalEquiv k (L × M)).symm (Φ y)
  have hH : ∀ (φ : (L × M) →ₗ[k] k) y, φ (H y) = τ (g (r (A φ • y))) := by
    intro φ y
    show φ ((Module.evalEquiv k (L × M)).symm (Φ y)) = _
    rw [Module.apply_evalEquiv_symm_apply]
    rfl
  let h : Y →ₗ[Module.End L (L × M)] (L × M) :=
    { toFun := H
      map_add' := fun y z => hsep _ _ fun φ => by
        rw [map_add φ, hH, hH, hH, smul_add, map_add r, map_add g, map_add τ]
      map_smul' := fun γ y => hsep _ _ fun φ => by
        rw [RingHom.id_apply, hH]
        show _ = (φ ∘ₗ γ.restrictScalars k) (H y)
        rw [hH, hAγ, mul_smul] }
  refine ⟨h, fun x => hsep _ _ fun φ => ?_⟩
  show φ (H (f x)) = _
  rw [hH, ← LinearMap.map_smul f (A φ) x, hr', map_smul g]
  exact hτA φ (g x)

theorem hom_free_projective (L M : Type) [Ring L] [AddCommGroup M] [Module L M] (n : ℕ)
    (h : Module.Projective (Module.End L (L × M)) (L × M)) :
    Module.Projective (Module.End L (L × M)) ((Fin n → L) →ₗ[L] (L × M)) := by
  classical
  let e := LinearEquiv.piRing L (L × M) (Fin n) (Module.End L (L × M))
  have : Module.Projective (Module.End L (L × M)) (Π₀ _ : Fin n, L × M) := inferInstance
  have : Module.Projective (Module.End L (L × M)) (Fin n → L × M) :=
    Module.Projective.of_equiv' DFinsupp.linearEquivFunOnFintype
  exact Module.Projective.of_equiv' e.symm

theorem hom_free_injective (L M : Type) [Ring L] [AddCommGroup M] [Module L M] (n : ℕ)
    (h : Module.Injective (Module.End L (L × M)) (L × M)) :
    Module.Injective (Module.End L (L × M)) ((Fin n → L) →ₗ[L] (L × M)) := by
  classical
  let e := LinearEquiv.piRing L (L × M) (Fin n) (Module.End L (L × M))
  have : Module.Injective (Module.End L (L × M)) (Fin n → L × M) := inferInstance
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h', hh'⟩ := Module.Injective.out f hf (e.toLinearMap ∘ₗ g)
  exact ⟨e.symm.toLinearMap ∘ₗ h', fun x => by simp [hh']⟩

/-- Maps into an injective module killing `range f = ker g` extend along `g`; combined with the same
property for `M` this gives it for `L × M`. -/
theorem hom_ext_G (L M : Type) [Ring L] [AddCommGroup M] [Module L M]
    (hLinj : Module.Injective L L) {P Q R : Type} [AddCommGroup P] [Module L P]
    [AddCommGroup Q] [Module L Q] [AddCommGroup R] [Module L R]
    (f : P →ₗ[L] Q) (g : Q →ₗ[L] R) (hfg : LinearMap.range f = LinearMap.ker g)
    (hM : ∀ φ : Q →ₗ[L] M, φ ∘ₗ f = 0 → ∃ ψ : R →ₗ[L] M, ψ ∘ₗ g = φ) :
    ∀ φ : Q →ₗ[L] (L × M), φ ∘ₗ f = 0 → ∃ ψ : R →ₗ[L] (L × M), ψ ∘ₗ g = φ := by
  intro φ hφ
  have hle : LinearMap.ker g ≤ LinearMap.ker ((LinearMap.fst L L M).comp φ) := by
    intro x hx
    rw [← hfg] at hx
    obtain ⟨p, rfl⟩ := hx
    have h := LinearMap.congr_fun hφ p
    rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h]
    rfl
  obtain ⟨ψ₂, h₂⟩ := hM ((LinearMap.snd L L M).comp φ)
    (by rw [LinearMap.comp_assoc, hφ, LinearMap.comp_zero])
  have hj : Function.Injective ((LinearMap.ker g).liftQ g le_rfl) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have := hLinj
  obtain ⟨ψ₁, h₁⟩ := Module.Injective.extension_property L L _ R _ hj
    ((LinearMap.ker g).liftQ ((LinearMap.fst L L M).comp φ) hle)
  refine ⟨ψ₁.prod ψ₂, LinearMap.ext fun x => Prod.ext ?_ ?_⟩
  · have := LinearMap.congr_fun h₁ (Submodule.Quotient.mk x)
    simpa using this
  · have := LinearMap.congr_fun h₂ x
    simpa using this

/-- Exactness of the Hom complex at one spot. -/
theorem precomp_exact (L M : Type) [Ring L] [AddCommGroup M] [Module L M] {P Q R : Type}
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q] [AddCommGroup R] [Module L R]
    (f : P →ₗ[L] Q) (g : Q →ₗ[L] R) (hfg : LinearMap.range f = LinearMap.ker g)
    (hext : ∀ φ : Q →ₗ[L] (L × M), φ ∘ₗ f = 0 → ∃ ψ : R →ₗ[L] (L × M), ψ ∘ₗ g = φ) :
    LinearMap.range (precomp L M g) = LinearMap.ker (precomp L M f) := by
  ext φ
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨ψ, rfl⟩
    rw [precomp_apply, precomp_apply]
    refine LinearMap.ext fun p => ?_
    have hp : f p ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f p
    rw [LinearMap.mem_ker] at hp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp, map_zero, LinearMap.zero_apply]
  · intro h
    obtain ⟨ψ, hψ⟩ := hext φ h
    exact ⟨ψ, hψ⟩

theorem precomp_injective (L M : Type) [Ring L] [AddCommGroup M] [Module L M] {P Q : Type}
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q] (f : P →ₗ[L] Q)
    (hf : Function.Surjective f) : Function.Injective (precomp L M f) := by
  intro φ ψ h
  exact (LinearMap.cancel_right hf).mp h

theorem phi_sum_single {L Y : Type} [Ring L] [AddCommGroup Y] [Module L Y] {n : ℕ}
    (φ : (Fin n → L) →ₗ[L] Y) (v : Fin n → L) : φ v = ∑ j, v j • φ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul]
  congr 1
  ext i
  simp [Pi.single_apply]

/-- If the endomorphism ring of `L × M` is self-injective then `M` is projective: a retraction of
precomposition with a free cover `ε` is precomposition with a section of `ε`. -/
theorem not_self_injective (L M : Type) [Ring L] [AddCommGroup M] [Module L M]
    (hM : ¬ Module.Projective L M) (n : ℕ) (ε : (Fin n → L) →ₗ[L] (L × M))
    (hε : Function.Surjective ε) :
    ¬ Module.Injective (Module.End L (L × M)) (Module.End L (L × M)) := by
  intro hI
  classical
  obtain ⟨r, hr⟩ := Module.Injective.extension_property (Module.End L (L × M))
    (Module.End L (L × M)) _ _ (precomp L M ε) (precomp_injective L M ε hε) LinearMap.id
  let E : Fin n → ((Fin n → L) →ₗ[L] (L × M)) :=
    fun j => (LinearMap.inl L L M).comp (LinearMap.proj j)
  let s : (L × M) →ₗ[L] (Fin n → L) :=
    LinearMap.pi (fun j => (LinearMap.fst L L M).comp (r (E j)))
  have hdec : ∀ φ : (Fin n → L) →ₗ[L] (L × M), φ = ∑ j,
      ((LinearMap.fst L L M).smulRight (φ (Pi.single j 1)) : Module.End L (L × M)) • E j := by
    intro φ
    refine LinearMap.ext fun v => ?_
    rw [phi_sum_single φ v, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [E]
  have hclaim : ∀ φ : (Fin n → L) →ₗ[L] (L × M), r φ = φ.comp s := by
    intro φ
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [hdec φ]
    rw [map_sum, LinearMap.sum_apply, LinearMap.comp_apply, phi_sum_single φ (s x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, Module.End.mul_apply, LinearMap.smulRight_apply]
    simp [s]
  have hsec : ε.comp s = LinearMap.id := by
    rw [← hclaim ε]
    have h1 := LinearMap.congr_fun hr 1
    rw [LinearMap.comp_apply, precomp_apply] at h1
    rw [show ε = (1 : Module.End L (L × M)).comp ε from rfl, h1]
    rfl
  have : Module.Projective L (L × M) := Module.Projective.of_split s ε hsec
  exact hM (Module.Projective.of_split (LinearMap.inr L L M) (LinearMap.snd L L M)
    (LinearMap.ext fun x => rfl))

/-! ### Part III: assembly -/

theorem bridge (k : Type) [Field k] (L : Type) [Ring L] [Algebra k L] [Module.Finite k L]
    (hsym : SymmetricOver k L) (M : Type) [AddCommGroup M] [Module L M] [Module k M]
    [IsScalarTower k L M] [Module.Finite k M] (hM : ¬ Module.Projective L M)
    (hExt : ∀ n : ℕ, 0 < n →
      Subsingleton (Abelian.Ext (ModuleCat.of L M) (ModuleCat.of L M) n)) :
    ¬ (type_of% @OMA.S_wpc_nakayama_conjecture.main) := by
  intro hmain
  haveI : IsNoetherianRing L := isNoetherian_of_tower k (inferInstance : IsNoetherian k L)
  haveI : Module.Finite L (L × M) := Module.Finite.of_restrictScalars_finite k L (L × M)
  obtain ⟨N, ε, δ, hε, h0, hδ, hHom⟩ :=
    hom_exact_resolution L (L × M) M (ext_prod L M M hExt)
  have hLinj : Module.Injective L L := sym_injective k L hsym
  haveI : FiniteDimensional k (Module.End L (L × M)) := gam_finite k L M
  haveI hproj : ∀ n, Module.Projective (Module.End L (L × M))
      ((Fin (N n) → L) →ₗ[L] (L × M)) :=
    fun n => hom_free_projective L M (N n) (G_projective L M)
  haveI hinj : ∀ n, Module.Injective (Module.End L (L × M))
      ((Fin (N n) → L) →ₗ[L] (L × M)) :=
    fun n => hom_free_injective L M (N n) (G_injective k L M hsym)
  refine not_self_injective L M hM (N 0) ε hε ?_
  exact hmain k (Module.End L (L × M)) (fun n => (Fin (N n) → L) →ₗ[L] (L × M))
    (precomp L M ε) (fun n => precomp L M (δ n))
    (precomp_injective L M ε hε)
    (precomp_exact L M (δ 0) ε h0 (hom_ext_surj L (δ 0) ε hε h0))
    (fun n => precomp_exact L M (δ (n + 1)) (δ n) (hδ n)
      (hom_ext_G L M hLinj (δ (n + 1)) (δ n) (hδ n) (hHom n)))

end OMA.NakBridge

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_nakayama_conjecture.main) := by
  obtain ⟨A, rA, aA, hfin, hsym, M, gM, mA, mk, htow, hMfin, hMproj, hExt⟩ :=
    OMA.NakBridge.tachikawa_core
  exact @OMA.NakBridge.bridge OMA.NakBridge.kT _ A rA aA hfin hsym M gM mA mk htow hMfin hMproj hExt
