import OMAStatements.S_wp_zariski_lipman_conjecture
-- Problem: Zariski–Lipman conjecture
-- Upstream: formal-conjectures statements/wp-zariski-lipman-conjecture.lean:0 (declaration OMA.S_wp_zariski_lipman_conjecture.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- STATUS: partial. The disproof is reduced to ONE open lemma, OMA.ZL.core_local: the classical
-- local form of the negated conjecture (a local ring of a finitely generated complex domain with
-- free derivation module that is not formally smooth). The only known source for such a ring is
-- the unrefereed manuscript OpenAI family 048, A singular normal affine surface with free tangent
-- sheaf (23 Sep 2026, https://github.com/openai/math, Apache-2.0), Theorem 1.1. No Lean
-- formalization of it exists. Proved here: derivations localize, the local to global shrinking
-- step, and non-smoothness criteria (cotangent dimension jump, non-projective differentials).

namespace OMA.ZL

/-- Bridge: a smooth complex algebra has projective Kaehler differentials. -/
lemma projective_kaehler_of_smooth (R : Type) [CommRing R] [Algebra ℂ R]
    (h : Algebra.Smooth ℂ R) : Module.Projective R (KaehlerDifferential ℂ R) := by
  have := h
  infer_instance

/-- Tool 1: over a domain, a finite module whose fibres at two primes have different
dimensions is not projective. -/
lemma not_projective_of_finrank_fiber_ne {R : Type*} [CommRing R] [IsDomain R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p q : Ideal R) [p.IsPrime] [q.IsPrime]
    (hne : Module.finrank p.ResidueField (p.Fiber M) ≠
      Module.finrank q.ResidueField (q.Fiber M)) :
    ¬ Module.Projective R M := by
  intro hproj
  exact hne ((p.finrank_fiber_eq_finrank (M := M)).trans (q.finrank_fiber_eq_finrank (M := M)).symm)

/-- Cotangent modules of equal ideals are linearly equivalent. -/
noncomputable def cotangentEquivOfEq {R : Type} [CommRing R] (I J : Ideal R) (h : I = J) :
    I.Cotangent ≃ₗ[R] J.Cotangent := by
  subst h
  exact LinearEquiv.refl R _

open TensorProduct in
/-- Tool 2: at a maximal ideal of a formally smooth finitely generated complex algebra, the
cotangent space has the dimension of the fibre of the Kaehler differentials. -/
lemma finrank_cotangent_eq_finrank_fiber {R : Type} [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) [Algebra.FormallySmooth ℂ R] (p : Ideal R) [p.IsMaximal] :
    Module.finrank (R ⧸ p) p.Cotangent =
      Module.finrank p.ResidueField (p.Fiber (KaehlerDifferential ℂ R)) := by
  let _ : Field (R ⧸ p) := Ideal.Quotient.field p
  have hf : Function.Surjective (algebraMap R (R ⧸ p)) := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (R ⧸ p) := inferInstance
  have : Module.Finite ℂ (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ p)
  have hbij : Function.Bijective (algebraMap ℂ (R ⧸ p)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : Algebra.FormallySmooth ℂ (R ⧸ p) :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ p)) hbij)
  have : Subsingleton (Ω[(R ⧸ p)⁄ℂ]) := KaehlerDifferential.subsingleton_of_surjective ℂ _ hbij.2
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor ℂ R (R ⧸ p)) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hf).2 inferInstance
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ R (R ⧸ p) hf
  have hsurj : Function.Surjective (KaehlerDifferential.kerCotangentToTensor ℂ R (R ⧸ p)) := by
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)
  have hker : RingHom.ker (algebraMap R (R ⧸ p)) = p := Ideal.mk_ker
  let e : p.Cotangent ≃ₗ[R] ((R ⧸ p) ⊗[R] KaehlerDifferential ℂ R) :=
    (cotangentEquivOfEq _ _ hker.symm).trans (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  let e' : p.Cotangent ≃ₗ[R ⧸ p] ((R ⧸ p) ⊗[R] KaehlerDifferential ℂ R) :=
    e.extendScalarsOfSurjective hf
  rw [e'.finrank_eq]
  let c := AlgebraTensorModule.cancelBaseChange R (R ⧸ p) p.ResidueField p.ResidueField
    (KaehlerDifferential ℂ R)
  change _ = Module.finrank p.ResidueField (p.ResidueField ⊗[R] KaehlerDifferential ℂ R)
  rw [← c.finrank_eq]
  exact (Module.finrank_baseChange (R := p.ResidueField) (S := R ⧸ p)
    (M' := (R ⧸ p) ⊗[R] KaehlerDifferential ℂ R)).symm

/-- Tool 3 (non-smoothness criterion): a finitely generated complex domain with two maximal
ideals whose cotangent spaces have different dimensions is not smooth. -/
theorem not_smooth_of_finrank_cotangent_ne {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) (p q : Ideal R) [p.IsMaximal] [q.IsMaximal]
    (hne : Module.finrank (R ⧸ p) p.Cotangent ≠ Module.finrank (R ⧸ q) q.Cotangent) :
    ¬ Algebra.Smooth ℂ R := by
  intro hs
  have hfs : Algebra.FormallySmooth ℂ R := hs.formallySmooth
  have hfp : Algebra.FinitePresentation ℂ R := hs.finitePresentation
  have hproj : Module.Projective R (KaehlerDifferential ℂ R) := inferInstance
  have hfin : Module.Finite R (KaehlerDifferential ℂ R) := inferInstance
  apply hne
  rw [finrank_cotangent_eq_finrank_fiber hft p, finrank_cotangent_eq_finrank_fiber hft q]
  exact (p.finrank_fiber_eq_finrank (M := KaehlerDifferential ℂ R)).trans
    (q.finrank_fiber_eq_finrank (M := KaehlerDifferential ℂ R)).symm

/-- Derivations localize: for a finitely generated complex algebra, the localization of the
derivation module is the derivation module of the localization. -/
theorem nonempty_localizedDerivationEquiv {A : Type} [CommRing A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (S : Submonoid A) :
    Nonempty (LocalizedModule S (Derivation ℂ A A) ≃ₗ[Localization S]
      Derivation ℂ (Localization S) (Localization S)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Module.Finite A (KaehlerDifferential ℂ A) := inferInstance
  have : Module.FinitePresentation A (KaehlerDifferential ℂ A) :=
    Module.finitePresentation_of_finite A _
  let T := Localization S
  let e1 : LocalizedModule S (Derivation ℂ A A) ≃ₗ[T]
      LocalizedModule S (KaehlerDifferential ℂ A →ₗ[A] A) :=
    IsLocalizedModule.mapEquiv S (LocalizedModule.mkLinearMap S _)
      (LocalizedModule.mkLinearMap S _) T (KaehlerDifferential.linearMapEquivDerivation ℂ A).symm
  let e2 : LocalizedModule S (KaehlerDifferential ℂ A →ₗ[A] A) ≃ₗ[T]
      (KaehlerDifferential ℂ T →ₗ[T] T) :=
    (IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S _)
      (IsLocalizedModule.mapExtendScalars S (KaehlerDifferential.map ℂ ℂ A T)
        (Algebra.linearMap A T) T)).extendScalarsOfIsLocalization S T
  exact ⟨(e1.trans e2).trans (KaehlerDifferential.linearMapEquivDerivation ℂ T)⟩

/-- Shrinking step (local to global): if the local ring of a finitely generated complex domain
at a prime has free derivation module but is not formally smooth, then some principal
localization is a finitely generated complex domain with free derivation module that is not
smooth. -/
theorem exists_global_of_local {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsPrime]
    (hfree : Module.Free (Localization.AtPrime m)
      (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)))
    (hns : ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m)) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R),
      Algebra.FiniteType ℂ R ∧ Module.Free R (Derivation ℂ R R) ∧ ¬ Algebra.Smooth ℂ R := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Module.Finite A (KaehlerDifferential ℂ A) := inferInstance
  have : Module.Finite A (KaehlerDifferential ℂ A →ₗ[A] A) := inferInstance
  have : Module.Finite A (Derivation ℂ A A) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation ℂ A)
  have : Module.FinitePresentation A (Derivation ℂ A A) :=
    Module.finitePresentation_of_finite A _
  obtain ⟨e⟩ := nonempty_localizedDerivationEquiv hft m.primeCompl
  have hfree' : Module.Free (Localization m.primeCompl)
      (LocalizedModule m.primeCompl (Derivation ℂ A A)) := Module.Free.of_equiv e.symm
  obtain ⟨f, hf, hff, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl (Derivation ℂ A A))
    (Localization m.primeCompl)
  obtain ⟨e'⟩ := nonempty_localizedDerivationEquiv hft (Submonoid.powers f)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf m.zero_mem
  have : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.mp hft
  have : Algebra.FiniteType A (Localization.Away f) := by
    have := IsLocalization.Away.finitePresentation (S := Localization.Away f) f
    infer_instance
  refine ⟨Localization.Away f, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.trans hft this, Module.Free.of_equiv e', ?_⟩
  intro hs
  have hsub := (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := ℂ) (A := A) (f := f)).mpr hs
  have hm : (⟨m, inferInstance⟩ : PrimeSpectrum A) ∈ (PrimeSpectrum.basicOpen f : Set _) := hf
  exact hns (hsub hm)

/-- Converse of the shrinking step: a finitely generated complex domain with free derivation
module that is not smooth has a prime whose local ring has free derivation module and is not
formally smooth. So `core_local` is equivalent to the negated target. -/
theorem exists_local_of_global {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) (hfree : Module.Free R (Derivation ℂ R R))
    (hns : ¬ Algebra.Smooth ℂ R) :
    ∃ (m : Ideal R) (_ : m.IsPrime),
      Module.Free (Localization.AtPrime m)
        (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ∧
      ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  have : Algebra.FinitePresentation ℂ R := Algebra.FinitePresentation.of_finiteType.mp hft
  by_contra hcon
  apply hns
  have hloc : Algebra.smoothLocus ℂ R = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    by_contra hp
    obtain ⟨e⟩ := nonempty_localizedDerivationEquiv hft p.asIdeal.primeCompl
    have : Module.Free (Localization p.asIdeal.primeCompl)
        (LocalizedModule p.asIdeal.primeCompl (Derivation ℂ R R)) :=
      Module.free_of_isLocalizedModule p.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (Derivation ℂ R R))
    exact hcon ⟨p.asIdeal, inferInstance, Module.Free.of_equiv e, hp⟩
  have := Algebra.smoothLocus_eq_univ_iff.mp hloc
  exact ⟨this, inferInstance⟩

/-- Over a finitely generated complex algebra, the map from the conormal space of a maximal
ideal to the fibre of the Kaehler differentials is injective (no smoothness needed). -/
lemma kerCotangentToTensor_injective_of_isMaximal {R : Type} [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) (p : Ideal R) [p.IsMaximal] :
    Function.Injective (KaehlerDifferential.kerCotangentToTensor ℂ R (R ⧸ p)) := by
  let _ : Field (R ⧸ p) := Ideal.Quotient.field p
  have hf : Function.Surjective (algebraMap R (R ⧸ p)) := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (R ⧸ p) := inferInstance
  have : Module.Finite ℂ (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ p)
  have hbij : Function.Bijective (algebraMap ℂ (R ⧸ p)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let σ : (R ⧸ p) ≃ₐ[ℂ] ℂ := (AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ p)) hbij).symm
  let g : (R ⧸ p) →ₐ[ℂ] R ⧸ (RingHom.ker (algebraMap R (R ⧸ p)) ^ 2) :=
    (Algebra.ofId ℂ _).comp σ.toAlgHom
  have hg : (IsScalarTower.toAlgHom ℂ R (R ⧸ p)).kerSquareLift.comp g = AlgHom.id ℂ (R ⧸ p) := by
    ext x
    obtain ⟨c, rfl⟩ := hbij.2 x
    simp only [AlgHom.commutes]
  obtain ⟨l, hl⟩ := (_root_.retractionKerCotangentToTensorEquivSection
    (R := ℂ) (P := R) (S := R ⧸ p) hf).symm ⟨g, hg⟩
  intro a b hab
  have h1 := LinearMap.congr_fun hl a
  have h2 := LinearMap.congr_fun hl b
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hab]

open TensorProduct in
/-- General form of Tool 2: at a maximal ideal of a finitely generated complex algebra, the
cotangent space has the dimension of the fibre of the Kaehler differentials. -/
lemma finrank_cotangent_eq_finrank_fiber_general {R : Type} [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) (p : Ideal R) [p.IsMaximal] :
    Module.finrank (R ⧸ p) p.Cotangent =
      Module.finrank p.ResidueField (p.Fiber (KaehlerDifferential ℂ R)) := by
  let _ : Field (R ⧸ p) := Ideal.Quotient.field p
  have hf : Function.Surjective (algebraMap R (R ⧸ p)) := Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℂ (R ⧸ p) := inferInstance
  have : Module.Finite ℂ (R ⧸ p) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ p)
  have hbij : Function.Bijective (algebraMap ℂ (R ⧸ p)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : Subsingleton (Ω[(R ⧸ p)⁄ℂ]) := KaehlerDifferential.subsingleton_of_surjective ℂ _ hbij.2
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor ℂ R (R ⧸ p)) :=
    kerCotangentToTensor_injective_of_isMaximal hft p
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ R (R ⧸ p) hf
  have hsurj : Function.Surjective (KaehlerDifferential.kerCotangentToTensor ℂ R (R ⧸ p)) := by
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)
  have hker : RingHom.ker (algebraMap R (R ⧸ p)) = p := Ideal.mk_ker
  let e : p.Cotangent ≃ₗ[R] ((R ⧸ p) ⊗[R] KaehlerDifferential ℂ R) :=
    (cotangentEquivOfEq _ _ hker.symm).trans (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  let e' : p.Cotangent ≃ₗ[R ⧸ p] ((R ⧸ p) ⊗[R] KaehlerDifferential ℂ R) :=
    e.extendScalarsOfSurjective hf
  rw [e'.finrank_eq]
  let c := AlgebraTensorModule.cancelBaseChange R (R ⧸ p) p.ResidueField p.ResidueField
    (KaehlerDifferential ℂ R)
  change _ = Module.finrank p.ResidueField (p.ResidueField ⊗[R] KaehlerDifferential ℂ R)
  rw [← c.finrank_eq]
  exact (Module.finrank_baseChange (R := p.ResidueField) (S := R ⧸ p)
    (M' := (R ⧸ p) ⊗[R] KaehlerDifferential ℂ R)).symm

open TensorProduct in
/-- Over a domain, if the stalk of a module at a prime is free, then the fibre dimension at that
prime equals the generic rank. -/
lemma finrank_fiber_eq_finrank_of_free_stalk {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime]
    (h : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
    Module.finrank p.ResidueField (p.Fiber M) = Module.finrank R M := by
  let Rp := Localization.AtPrime p
  have hfree' : Module.Free Rp (Rp ⊗[R] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct p.primeCompl M)
  let e : p.ResidueField ⊗[Rp] (Rp ⊗[R] M) ≃ₗ[p.ResidueField] p.ResidueField ⊗[R] M :=
    AlgebraTensorModule.cancelBaseChange _ _ _ _ _
  change Module.finrank p.ResidueField (p.ResidueField ⊗[R] M) = _
  rw [← e.finrank_eq, Module.finrank_baseChange,
    ← (LocalizedModule.equivTensorProduct p.primeCompl M).finrank_eq]
  have hp : p.primeCompl ≤ nonZeroDivisors R := p.primeCompl_le_nonZeroDivisors
  rw [IsLocalization.finrank_eq Rp p.primeCompl hp,
    IsLocalizedModule.finrank_eq p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) hp]

/-- Local criterion: at a maximal ideal m of a finitely generated complex domain, if the cotangent
space dimension differs from the generic rank of the Kaehler differentials, then the local ring
at m is not formally smooth. -/
theorem not_formallySmooth_localization_of_finrank_cotangent_ne {A : Type} [CommRing A]
    [IsDomain A] [Algebra ℂ A] (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hne : Module.finrank (A ⧸ m) m.Cotangent ≠ Module.finrank A (KaehlerDifferential ℂ A)) :
    ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  intro hfs
  have : Algebra.FiniteType ℂ A := hft
  have hmem : (⟨m, inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus ℂ A := hfs
  rw [Algebra.smoothLocus_eq_compl_support_inter] at hmem
  have hfree := Module.mem_freeLocus.mp hmem.2
  apply hne
  rw [finrank_cotangent_eq_finrank_fiber_general hft m]
  exact finrank_fiber_eq_finrank_of_free_stalk m hfree

/-- Refinement of the converse: the prime can be taken maximal (a closed point). -/
theorem exists_local_maximal_of_global {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) (hfree : Module.Free R (Derivation ℂ R R))
    (hns : ¬ Algebra.Smooth ℂ R) :
    ∃ (m : Ideal R) (_ : m.IsMaximal),
      Module.Free (Localization.AtPrime m)
        (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ∧
      ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  have : Algebra.FinitePresentation ℂ R := Algebra.FinitePresentation.of_finiteType.mp hft
  obtain ⟨p, hp, -, hpns⟩ := exists_local_of_global hft hfree hns
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  refine ⟨m, hm, ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_localizedDerivationEquiv hft m.primeCompl
    have : Module.Free (Localization m.primeCompl)
        (LocalizedModule m.primeCompl (Derivation ℂ R R)) :=
      Module.free_of_isLocalizedModule m.primeCompl
        (LocalizedModule.mkLinearMap m.primeCompl (Derivation ℂ R R))
    exact Module.Free.of_equiv e
  · intro hms
    have hmem : (⟨m, inferInstance⟩ : PrimeSpectrum R) ∈ Algebra.smoothLocus ℂ R := hms
    have hspec : (⟨p, hp⟩ : PrimeSpectrum R) ⤳ (⟨m, inferInstance⟩ : PrimeSpectrum R) :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hpm
    exact hpns ((Algebra.isOpen_smoothLocus (R := ℂ) (A := R)).stableUnderGeneralization
      hspec hmem)

open TensorProduct in
/-- Freeness descends from the completion: a finite module over a Noetherian local ring is free
as soon as its base change to the adic completion at the maximal ideal is free. -/
theorem free_of_free_adicCompletion_tensor {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M]
    (h : Module.Free (AdicCompletion (IsLocalRing.maximalIdeal O) O)
      (AdicCompletion (IsLocalRing.maximalIdeal O) O ⊗[O] M)) :
    Module.Free O M := by
  have : Module.FaithfullyFlat O (AdicCompletion (IsLocalRing.maximalIdeal O) O) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat O M :=
    Module.Flat.of_flat_tensorProduct O M (AdicCompletion (IsLocalRing.maximalIdeal O) O)
  exact Module.free_of_flat_of_isLocalRing

/-- Uniqueness of extension to the completion: an additive self-map of the adic completion of a
Noetherian local ring that satisfies the Leibniz rule and vanishes on the image of the ring is
zero. In particular a derivation of the completion is determined by its restriction to the ring. -/
theorem leibniz_map_adicCompletion_eq_zero {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O]
    (D : AdicCompletion (IsLocalRing.maximalIdeal O) O →+
      AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (hleib : ∀ x y, D (x * y) = x * D y + y * D x)
    (hO : ∀ a : O, D (algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a) = 0) :
    D = 0 := by
  have hlin : ∀ (a : O) (z : AdicCompletion (IsLocalRing.maximalIdeal O) O), D (a • z) = a • D z := by
    intro a z
    rw [Algebra.smul_def, Algebra.smul_def, hleib, hO, mul_zero, add_zero]
  have hmap : ∀ n : ℕ, ∀ z ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))), D z ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
    intro n z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro a ha m _
      rw [hlin]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  have hfg : (IsLocalRing.maximalIdeal O).FG := IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)
  have hdense : ∀ (x : AdicCompletion (IsLocalRing.maximalIdeal O) O) (n : ℕ), ∃ a : O,
      x - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
    intro x n
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (IsLocalRing.maximalIdeal O) O n x)
    refine ⟨a, ?_⟩
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, ha, sub_self]
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.zero_apply]
  apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal O) (D x)
  intro n
  rw [SModEq.zero]
  obtain ⟨a, ha⟩ := hdense x n
  have h1 := hmap n _ ha
  rwa [map_sub, hO, sub_zero] at h1

/-- Continuity: an additive map from a Noetherian local ring to its adic completion that satisfies
the Leibniz rule sends the (n+1)-st power of the maximal ideal into the n-th power times the
completion. -/
theorem leibniz_map_pow_le {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (d : O →+ AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (hleib : ∀ a b : O, d (a * b) = a • d b + b • d a) (n : ℕ) :
    ∀ x ∈ IsLocalRing.maximalIdeal O ^ (n + 1),
      d x ∈ (IsLocalRing.maximalIdeal O ^ n •
        (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact Submodule.mem_top
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [hleib]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := Submodule.smul_mem_smul ha (ih b hb)
        rwa [← Submodule.mul_smul, ← pow_succ'] at h1
      · exact Submodule.smul_mem_smul hb Submodule.mem_top
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy

/-- Limits of derivative sequences: for an additive Leibniz map d from a Noetherian local ring to
its adic completion and an adic Cauchy sequence a, the sequence of values d (a (n + 1)) converges
in the completion. -/
theorem dlim_exists {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (d : O →+ AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (hleib : ∀ a b : O, d (a * b) = a • d b + b • d a)
    (a : ℕ → O) (ha : ∀ {m n}, m ≤ n → a m ≡ a n [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))]) :
    ∃ L : AdicCompletion (IsLocalRing.maximalIdeal O) O, ∀ n,
      d (a (n + 1)) ≡ L [SMOD (IsLocalRing.maximalIdeal O ^ n •
        (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O)))] := by
  have hfg : (IsLocalRing.maximalIdeal O).FG := IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)
  have := AdicCompletion.isAdicComplete (I := IsLocalRing.maximalIdeal O) (M := O) hfg
  refine IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal O) (fun n => d (a (n + 1))) ?_
  intro m n hmn
  have h1 := ha (Nat.succ_le_succ hmn)
  rw [SModEq.sub_mem] at h1 ⊢
  rw [← map_sub]
  refine leibniz_map_pow_le d hleib m _ ?_
  simpa using h1

/-- Existence of the extension: an additive Leibniz map from a Noetherian local ring to its adic
completion extends to an additive Leibniz self-map of the completion. -/
theorem exists_leibniz_extension_adicCompletion {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O]
    (d : O →+ AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (hleib : ∀ a b : O, d (a * b) = a • d b + b • d a) :
    ∃ D : AdicCompletion (IsLocalRing.maximalIdeal O) O →+
        AdicCompletion (IsLocalRing.maximalIdeal O) O,
      (∀ x y, D (x * y) = x * D y + y * D x) ∧
      ∀ a : O, D (algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a) = d a := by
  have hfg : (IsLocalRing.maximalIdeal O).FG := IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)
  have := AdicCompletion.isAdicComplete (I := IsLocalRing.maximalIdeal O) (M := O) hfg
  have K : ∀ (c : O) (k : ℕ), algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) c ∈
      (IsLocalRing.maximalIdeal O ^ k • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) →
      c ∈ IsLocalRing.maximalIdeal O ^ k := by
    intro c k h
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    simpa using h
  have hmul : ∀ (n : ℕ) (z w : AdicCompletion (IsLocalRing.maximalIdeal O) O),
      z ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) →
      z * w ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
    intro n z w hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr m _
      rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [add_mul]
      exact Submodule.add_mem _ hx hy
  have hmono : ∀ {m n : ℕ}, m ≤ n →
      (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) ≤
      (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) :=
    fun h => Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hdense : ∀ (x : AdicCompletion (IsLocalRing.maximalIdeal O) O) (n : ℕ), ∃ a : O,
      x - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
    intro x n
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval (IsLocalRing.maximalIdeal O) O n x)
    refine ⟨a, ?_⟩
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, ha, sub_self]
  have hex : ∀ x : AdicCompletion (IsLocalRing.maximalIdeal O) O, ∃ L : AdicCompletion (IsLocalRing.maximalIdeal O) O,
      ∀ (n : ℕ) (a : O), x - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a ∈
        (IsLocalRing.maximalIdeal O ^ (n + 1) • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) →
        d a - L ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
    intro x
    choose a ha using hdense x
    have hc : ∀ {m n}, m ≤ n → a m ≡ a n [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))] := by
      intro m n hmn
      rw [SModEq.sub_mem]
      have := K (a m - a n) m (by
        rw [map_sub]
        have := Submodule.sub_mem _ (hmono hmn (ha n)) (ha m)
        convert this using 1
        abel)
      simpa using this
    obtain ⟨L, hL⟩ := dlim_exists d hleib a hc
    refine ⟨L, fun n a' ha' => ?_⟩
    have h1 := hL n
    rw [SModEq.sub_mem] at h1
    have hk := K (a' - a (n + 1)) (n + 1) (by
      rw [map_sub]
      have := Submodule.sub_mem _ (ha (n + 1)) ha'
      convert this using 1
      abel)
    have h2 := leibniz_map_pow_le d hleib n _ hk
    rw [map_sub] at h2
    have := Submodule.add_mem _ h2 h1
    convert this using 1
    abel
  choose D0 hD0 using hex
  have huniq : ∀ (x L L' : AdicCompletion (IsLocalRing.maximalIdeal O) O),
      (∀ (n : ℕ) (a : O), x - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a ∈
        (IsLocalRing.maximalIdeal O ^ (n + 1) • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) →
        d a - L ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O)))) →
      (∀ (n : ℕ) (a : O), x - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a ∈
        (IsLocalRing.maximalIdeal O ^ (n + 1) • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) →
        d a - L' ∈ (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O)))) →
      D0 x = L → L = L' := by
    intro x L L' hL hL' _
    rw [← sub_eq_zero]
    apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal O) (L - L')
    intro n
    rw [SModEq.zero]
    obtain ⟨a, ha⟩ := hdense x (n + 1)
    have := Submodule.sub_mem _ (hL' n a ha) (hL n a ha)
    rwa [sub_sub_sub_cancel_left] at this
  have hadd : ∀ x y, D0 (x + y) = D0 x + D0 y := by
    intro x y
    refine huniq (x + y) _ _ (hD0 (x + y)) ?_ rfl
    intro n a ha
    obtain ⟨b, hb⟩ := hdense x (n + 1)
    have hc : y - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) (a - b) ∈
        (IsLocalRing.maximalIdeal O ^ (n + 1) • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
      have := Submodule.sub_mem _ ha hb
      rw [map_sub]
      convert this using 1
      abel
    have e : d a - (D0 x + D0 y) = (d b - D0 x) + (d (a - b) - D0 y) := by
      rw [map_sub]; abel
    rw [e]
    exact Submodule.add_mem _ (hD0 x n b hb) (hD0 y n _ hc)
  refine ⟨AddMonoidHom.mk' D0 hadd, ?_, ?_⟩
  · intro x y
    simp only [AddMonoidHom.mk'_apply]
    refine huniq (x * y) _ _ (hD0 (x * y)) ?_ rfl
    intro n a ha
    obtain ⟨b, hb⟩ := hdense x (n + 1)
    obtain ⟨c, hc⟩ := hdense y (n + 1)
    have hbc : x * y - algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) (b * c) ∈
        (IsLocalRing.maximalIdeal O ^ (n + 1) • (⊤ : Submodule O (AdicCompletion (IsLocalRing.maximalIdeal O) O))) := by
      rw [map_mul, show x * y - algebraMap O _ b * algebraMap O _ c =
        (x - algebraMap O _ b) * y + (y - algebraMap O _ c) * algebraMap O _ b by ring]
      exact Submodule.add_mem _ (hmul _ _ _ hb) (hmul _ _ _ hc)
    have hk := K (a - b * c) (n + 1) (by
      have := Submodule.sub_mem _ hbc ha
      rw [map_sub]
      convert this using 1
      ring)
    have h1 := leibniz_map_pow_le d hleib n _ hk
    rw [map_sub, hleib, Algebra.smul_def, Algebra.smul_def] at h1
    have e : d a - (x * D0 y + y * D0 x) =
        (d a - (algebraMap O _ b * d c + algebraMap O _ c * d b)) +
        ((d c - D0 y) * algebraMap O _ b + (algebraMap O _ b - x) * D0 y) +
        ((d b - D0 x) * algebraMap O _ c + (algebraMap O _ c - y) * D0 x) := by ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.add_mem _
      (hmul _ _ _ (hD0 y n c hc)) (hmul _ _ _ ?_)))
      (Submodule.add_mem _ (hmul _ _ _ (hD0 x n b hb)) (hmul _ _ _ ?_))
    · exact hmono (Nat.le_succ n) (by rw [← neg_sub]; exact Submodule.neg_mem _ hb)
    · exact hmono (Nat.le_succ n) (by rw [← neg_sub]; exact Submodule.neg_mem _ hc)
  · intro a
    simp only [AddMonoidHom.mk'_apply]
    refine huniq _ _ _ (hD0 _) ?_ rfl
    intro n a' ha'
    rw [← map_sub] at ha'
    have hk := K _ _ ha'
    rw [← neg_sub, ← map_sub]
    exact Submodule.neg_mem _ (leibniz_map_pow_le d hleib n _ hk)

/-- Derivation-type maps from a Noetherian local ring to its adic completion extend uniquely to
the completion. -/
theorem existsUnique_leibniz_extension_adicCompletion {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O]
    (d : O →+ AdicCompletion (IsLocalRing.maximalIdeal O) O)
    (hleib : ∀ a b : O, d (a * b) = a • d b + b • d a) :
    ∃! D : AdicCompletion (IsLocalRing.maximalIdeal O) O →+
        AdicCompletion (IsLocalRing.maximalIdeal O) O,
      (∀ x y, D (x * y) = x * D y + y * D x) ∧
      ∀ a : O, D (algebraMap O (AdicCompletion (IsLocalRing.maximalIdeal O) O) a) = d a := by
  obtain ⟨D, hD1, hD2⟩ := exists_leibniz_extension_adicCompletion d hleib
  refine ⟨D, ⟨hD1, hD2⟩, ?_⟩
  rintro D' ⟨hD'1, hD'2⟩
  have hz : D' - D = 0 := by
    apply leibniz_map_adicCompletion_eq_zero
    · intro x y
      simp only [AddMonoidHom.sub_apply, hD1, hD'1]
      ring
    · intro a
      simp only [AddMonoidHom.sub_apply, hD2, hD'2, sub_self]
  exact sub_eq_zero.mp hz

section ZLHom

open TensorProduct

theorem zl_phi_natural {R : Type*} [CommRing R]
    (S : Type*) [AddCommGroup S] [Module R S]
    {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
    (N : Type*) [AddCommGroup N] [Module R N] (u : P →ₗ[R] P') :
    lTensorHomToHomLTensor (RingHom.id R) P S N ∘ₗ (LinearMap.lcomp R N u).lTensor S =
      LinearMap.lcomp R (S ⊗[R] N) u ∘ₗ lTensorHomToHomLTensor (RingHom.id R) P' S N := by
  apply TensorProduct.ext'
  intro s f
  ext x
  simp [lTensorHomToHomLTensor_apply]

theorem zl_phi_free_bijective {R : Type*} [CommRing R]
    (S : Type*) [AddCommGroup S] [Module R S] (n : ℕ)
    (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Bijective (lTensorHomToHomLTensor (RingHom.id R) (Fin n → R) S N) := by
  rw [← lTensorHomEquivHomLTensor_toLinearMap]
  exact (lTensorHomEquivHomLTensor R (Fin n → R) S N).bijective

theorem zl_hom_exact {R : Type*} [CommRing R]
    {A B M : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M]
    (N : Type*) [AddCommGroup N] [Module R N]
    (g : A →ₗ[R] B) (p : B →ₗ[R] M) (hp : Function.Surjective p) (hex : Function.Exact g p) :
    Function.Exact (LinearMap.lcomp R N p) (LinearMap.lcomp R N g) := by
  intro h
  constructor
  · intro h0
    have hle : LinearMap.ker p ≤ LinearMap.ker h := by
      intro x hx
      have : x ∈ LinearMap.range g := (hex x).1 hx
      obtain ⟨y, rfl⟩ := this
      have := LinearMap.congr_fun h0 y
      simpa using this
    refine ⟨(LinearMap.ker p).liftQ h hle ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, ?_⟩
    ext x
    have e1 : (p.quotKerEquivOfSurjective hp).symm (p x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [e1]
  · rintro ⟨f, rfl⟩
    refine LinearMap.ext fun y => ?_
    have : p (g y) = 0 := (hex (g y)).2 ⟨y, rfl⟩
    simp [this]

theorem lTensorHomToHomLTensor_bijective_of_flat {R : Type*} [CommRing R]
    (S : Type*) [AddCommGroup S] [Module R S] [Module.Flat R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (N : Type*) [AddCommGroup N] [Module R N] :
    Function.Bijective (lTensorHomToHomLTensor (RingHom.id R) M S N) := by
  obtain ⟨n, m, p, g, hp, hex⟩ := Module.FinitePresentation.exists_fin' R M
  have natp := zl_phi_natural S N p
  have natg := zl_phi_natural S N g
  have hpinj : Function.Injective (LinearMap.lcomp R N p) := by
    intro f1 f2 h
    ext x
    obtain ⟨y, rfl⟩ := hp x
    exact LinearMap.congr_fun h y
  have hpinj' : Function.Injective (LinearMap.lcomp R (S ⊗[R] N) p) := by
    intro f1 f2 h
    ext x
    obtain ⟨y, rfl⟩ := hp x
    exact LinearMap.congr_fun h y
  have hb := zl_phi_free_bijective (R := R) S n N
  have ha := zl_phi_free_bijective (R := R) S m N
  have hTinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ hpinj
  have hTex := Module.Flat.lTensor_exact S (zl_hom_exact N g p hp hex)
  constructor
  · intro x y hxy
    apply hTinj
    apply hb.1
    have h1 := LinearMap.congr_fun natp x
    have h2 := LinearMap.congr_fun natp y
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, hxy]
  · intro G
    obtain ⟨t, ht⟩ := hb.2 (G ∘ₗ p)
    have h0 : ((LinearMap.lcomp R N g).lTensor S) t = 0 := by
      apply ha.1
      have h1 := LinearMap.congr_fun natg t
      simp only [LinearMap.comp_apply] at h1
      rw [h1, ht, map_zero]
      refine LinearMap.ext fun y => ?_
      have : p (g y) = 0 := (hex (g y)).2 ⟨y, rfl⟩
      simp [this]
    obtain ⟨t', rfl⟩ := (hTex t).1 h0
    refine ⟨t', ?_⟩
    apply hpinj'
    have h1 := LinearMap.congr_fun natp t'
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, ht]
    rfl

end ZLHom

/-- Flat base change of Hom to the completion of a Noetherian local ring: for a finite module M,
the canonical map from completion tensor Hom(M, N) to Hom(M, completion tensor N) is bijective. -/
theorem lTensorHomToHomLTensor_adicCompletion_bijective {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (M : Type*) [AddCommGroup M] [Module O M] [Module.Finite O M]
    (N : Type*) [AddCommGroup N] [Module O N] :
    Function.Bijective (TensorProduct.lTensorHomToHomLTensor (RingHom.id O) M
      (AdicCompletion (IsLocalRing.maximalIdeal O) O) N) := by
  have : Module.FinitePresentation O M := Module.finitePresentation_of_finite O M
  exact lTensorHomToHomLTensor_bijective_of_flat _ M N

open TensorProduct in
/-- Assembly step for the completion: over a Noetherian local complex algebra with finite Kaehler
differentials, the completed derivation module is the module of linear maps from the Kaehler
differentials into the completion (that is, of derivations with values in the completion). -/
theorem nonempty_completion_tensor_derivation_equiv {O : Type} [CommRing O] [Algebra ℂ O]
    [IsLocalRing O] [IsNoetherianRing O] [Module.Finite O (KaehlerDifferential ℂ O)] :
    Nonempty ((AdicCompletion (IsLocalRing.maximalIdeal O) O ⊗[O] Derivation ℂ O O) ≃ₗ[O]
      (KaehlerDifferential ℂ O →ₗ[O] AdicCompletion (IsLocalRing.maximalIdeal O) O ⊗[O] O)) :=
  ⟨(LinearEquiv.lTensor _ (KaehlerDifferential.linearMapEquivDerivation ℂ O).symm).trans
    (LinearEquiv.ofBijective _ (lTensorHomToHomLTensor_adicCompletion_bijective
      (KaehlerDifferential ℂ O) O))⟩

open TensorProduct in
/-- The assembly step in the setting of the core: for the local ring of a finitely generated
complex algebra at a prime, the completed derivation module is the module of linear maps from the
Kaehler differentials into the completion. -/
theorem nonempty_completion_tensor_derivation_equiv_localization {A : Type} [CommRing A]
    [Algebra ℂ A] (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsPrime] :
    Nonempty ((AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m))
        (Localization.AtPrime m) ⊗[Localization.AtPrime m]
        Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ≃ₗ[Localization.AtPrime m]
      (KaehlerDifferential ℂ (Localization.AtPrime m) →ₗ[Localization.AtPrime m]
        AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m))
          (Localization.AtPrime m) ⊗[Localization.AtPrime m] Localization.AtPrime m)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have : Algebra.EssFiniteType A (Localization.AtPrime m) := .of_isLocalization _ m.primeCompl
  have : Algebra.EssFiniteType ℂ (Localization.AtPrime m) := .comp _ A _
  have : Module.Finite (Localization.AtPrime m) (KaehlerDifferential ℂ (Localization.AtPrime m)) :=
    inferInstance
  exact nonempty_completion_tensor_derivation_equiv

open TensorProduct in
/-- Bridge from non-regularity: let m be a maximal ideal of a finitely generated complex domain A
such that the Krull dimension of the local ring at m equals the generic rank of the Kaehler
differentials (a standard fact for varieties that is not yet in Mathlib and is taken here as a
hypothesis). If the local ring at m is not regular, then it is not formally smooth. -/
theorem not_formallySmooth_of_not_isRegularLocalRing {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hdim : ringKrullDim (Localization.AtPrime m) =
      (Module.finrank A (KaehlerDifferential ℂ A) : ℕ))
    (hnr : ¬ IsRegularLocalRing (Localization.AtPrime m)) :
    ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  intro hfs
  apply hnr
  let O := Localization.AtPrime m
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing m.primeCompl O inferInstance
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdim]
  congr 1
  let κ := IsLocalRing.ResidueField O
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType ℂ (A ⧸ m) := inferInstance
  have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  have hbij : Function.Bijective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hκ : Function.Surjective (algebraMap ℂ κ) := by
    intro x
    obtain ⟨y, rfl⟩ := m.bijective_algebraMap_quotient_residueField.2 x
    obtain ⟨c, rfl⟩ := hbij.2 y
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ A κ, IsScalarTower.algebraMap_apply ℂ A (A ⧸ m),
      ← IsScalarTower.algebraMap_apply A (A ⧸ m) m.ResidueField]
  have hbijκ : Function.Bijective (algebraMap ℂ κ) := ⟨(algebraMap ℂ κ).injective, hκ⟩
  have : Algebra.FormallySmooth ℂ κ :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId ℂ κ) hbijκ)
  have : Subsingleton (Ω[κ⁄ℂ]) := KaehlerDifferential.subsingleton_of_surjective ℂ _ hκ
  have hf : Function.Surjective (algebraMap O κ) := IsLocalRing.residue_surjective
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor ℂ O κ) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hf).2 inferInstance
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ O κ hf
  have hsurj : Function.Surjective (KaehlerDifferential.kerCotangentToTensor ℂ O κ) := by
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)
  have hker : RingHom.ker (algebraMap O κ) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.ker_residue
  let e : IsLocalRing.CotangentSpace O ≃ₗ[O] (κ ⊗[O] KaehlerDifferential ℂ O) :=
    (cotangentEquivOfEq _ _ hker.symm).trans (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  let e' : IsLocalRing.CotangentSpace O ≃ₗ[κ] (κ ⊗[O] KaehlerDifferential ℂ O) :=
    e.extendScalarsOfSurjective hf
  have : Algebra.EssFiniteType A O := .of_isLocalization _ m.primeCompl
  have : Algebra.EssFiniteType ℂ O := .comp _ A _
  have : Module.Free O (KaehlerDifferential ℂ O) := Module.free_of_flat_of_isLocalRing
  rw [e'.finrank_eq, Module.finrank_baseChange]
  have hp : m.primeCompl ≤ nonZeroDivisors A := m.primeCompl_le_nonZeroDivisors
  rw [IsLocalization.finrank_eq O m.primeCompl hp,
    IsLocalizedModule.finrank_eq m.primeCompl (KaehlerDifferential.map ℂ ℂ A O) hp]

open TensorProduct in
/-- For a formally smooth local ring at a maximal ideal of a finitely generated complex domain, the
dimension of the cotangent space equals the generic rank of the Kaehler differentials. -/
theorem finrank_cotangentSpace_localization_of_formallySmooth {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hfs : Algebra.FormallySmooth ℂ (Localization.AtPrime m)) :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime m))
      (IsLocalRing.CotangentSpace (Localization.AtPrime m)) =
      Module.finrank A (KaehlerDifferential ℂ A) := by
  let O := Localization.AtPrime m
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing O := IsLocalization.isNoetherianRing m.primeCompl O inferInstance
  let κ := IsLocalRing.ResidueField O
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType ℂ (A ⧸ m) := inferInstance
  have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
  have hbij : Function.Bijective (algebraMap ℂ (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have hκ : Function.Surjective (algebraMap ℂ κ) := by
    intro x
    obtain ⟨y, rfl⟩ := m.bijective_algebraMap_quotient_residueField.2 x
    obtain ⟨c, rfl⟩ := hbij.2 y
    refine ⟨c, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℂ A κ, IsScalarTower.algebraMap_apply ℂ A (A ⧸ m),
      ← IsScalarTower.algebraMap_apply A (A ⧸ m) m.ResidueField]
  have hbijκ : Function.Bijective (algebraMap ℂ κ) := ⟨(algebraMap ℂ κ).injective, hκ⟩
  have : Algebra.FormallySmooth ℂ κ :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Algebra.ofId ℂ κ) hbijκ)
  have : Subsingleton (Ω[κ⁄ℂ]) := KaehlerDifferential.subsingleton_of_surjective ℂ _ hκ
  have hf : Function.Surjective (algebraMap O κ) := IsLocalRing.residue_surjective
  have hinj : Function.Injective (KaehlerDifferential.kerCotangentToTensor ℂ O κ) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff hf).2 inferInstance
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℂ O κ hf
  have hsurj : Function.Surjective (KaehlerDifferential.kerCotangentToTensor ℂ O κ) := by
    intro y
    exact (hex y).1 (Subsingleton.elim _ _)
  have hker : RingHom.ker (algebraMap O κ) = IsLocalRing.maximalIdeal O :=
    IsLocalRing.ker_residue
  let e : IsLocalRing.CotangentSpace O ≃ₗ[O] (κ ⊗[O] KaehlerDifferential ℂ O) :=
    (cotangentEquivOfEq _ _ hker.symm).trans (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩)
  let e' : IsLocalRing.CotangentSpace O ≃ₗ[κ] (κ ⊗[O] KaehlerDifferential ℂ O) :=
    e.extendScalarsOfSurjective hf
  have : Algebra.EssFiniteType A O := .of_isLocalization _ m.primeCompl
  have : Algebra.EssFiniteType ℂ O := .comp _ A _
  have : Module.Free O (KaehlerDifferential ℂ O) := Module.free_of_flat_of_isLocalRing
  rw [e'.finrank_eq, Module.finrank_baseChange]
  have hp : m.primeCompl ≤ nonZeroDivisors A := m.primeCompl_le_nonZeroDivisors
  rw [IsLocalization.finrank_eq O m.primeCompl hp,
    IsLocalizedModule.finrank_eq m.primeCompl (KaehlerDifferential.map ℂ ℂ A O) hp]

/-- Bridge from non-regularity with a weaker dimension hypothesis: it is enough that the Krull
dimension of the local ring at m is at least the generic rank of the Kaehler differentials. -/
theorem not_formallySmooth_of_not_isRegularLocalRing_of_le {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hdim : ((Module.finrank A (KaehlerDifferential ℂ A) : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime m))
    (hnr : ¬ IsRegularLocalRing (Localization.AtPrime m)) :
    ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  intro hfs
  apply hnr
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    finrank_cotangentSpace_localization_of_formallySmooth hft m hfs]
  exact hdim


open TensorProduct in
/-- Completed form of the freeness clause: for the local ring of a finitely generated complex
algebra at a prime, freeness of the derivation module can be checked after base change to the
adic completion. -/
theorem free_derivation_localization_of_completion {A : Type} [CommRing A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsPrime]
    (h : Module.Free
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
        ⊗[Localization.AtPrime m]
        Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m))) :
    Module.Free (Localization.AtPrime m)
      (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have : Algebra.EssFiniteType A (Localization.AtPrime m) := .of_isLocalization _ m.primeCompl
  have : Algebra.EssFiniteType ℂ (Localization.AtPrime m) := .comp _ A _
  have : Module.Finite (Localization.AtPrime m) (KaehlerDifferential ℂ (Localization.AtPrime m)) :=
    inferInstance
  have : Module.Finite (Localization.AtPrime m)
      (KaehlerDifferential ℂ (Localization.AtPrime m) →ₗ[Localization.AtPrime m]
        Localization.AtPrime m) := inferInstance
  have : Module.Finite (Localization.AtPrime m)
      (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation ℂ (Localization.AtPrime m))
  exact free_of_free_adicCompletion_tensor _ h

open TensorProduct in
/-- Master reduction (interface to Theorem 1.1 of the manuscript cited in the header). The negated
target follows from a maximal ideal m of a finitely generated complex domain A such that
(1) the derivation module of the local ring at m is free after base change to its completion,
(2) the local ring at m is not regular, and
(3) its Krull dimension equals the generic rank of the Kaehler differentials (standard for
varieties, not yet in Mathlib). -/
theorem negated_global_of_singular_point {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hfree : Module.Free
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
        ⊗[Localization.AtPrime m]
        Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)))
    (hdim : ringKrullDim (Localization.AtPrime m) =
      (Module.finrank A (KaehlerDifferential ℂ A) : ℕ))
    (hnr : ¬ IsRegularLocalRing (Localization.AtPrime m)) :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R], Algebra.FiniteType ℂ R →
      Module.Free R (Derivation ℂ R R) → Algebra.Smooth ℂ R := by
  intro h
  obtain ⟨R, _, _, _, hft', hfree', hns'⟩ := exists_global_of_local hft m
    (free_derivation_localization_of_completion hft m hfree)
    (not_formallySmooth_of_not_isRegularLocalRing hft m hdim hnr)
  exact hns' (h R hft' hfree')

open TensorProduct in
/-- Second interface, with no Krull dimension and no regularity: the negated target follows from
a maximal ideal m of a finitely generated complex domain A such that
(1) the derivation module of the local ring at m is free after base change to its completion, and
(2) the dimension of the cotangent space at m differs from the generic rank of the Kaehler
differentials. -/
theorem negated_global_of_cotangent_jump {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hfree : Module.Free
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
        ⊗[Localization.AtPrime m]
        Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)))
    (hne : Module.finrank (A ⧸ m) m.Cotangent ≠ Module.finrank A (KaehlerDifferential ℂ A)) :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R], Algebra.FiniteType ℂ R →
      Module.Free R (Derivation ℂ R R) → Algebra.Smooth ℂ R := by
  intro h
  obtain ⟨R, _, _, _, hft', hfree', hns'⟩ := exists_global_of_local hft m
    (free_derivation_localization_of_completion hft m hfree)
    (not_formallySmooth_localization_of_finrank_cotangent_ne hft m hne)
  exact hns' (h R hft' hfree')

open TensorProduct in
/-- Master reduction with the weaker dimension hypothesis: the Krull dimension of the local ring
at m only needs to be at least the generic rank of the Kaehler differentials. -/
theorem negated_global_of_singular_point_of_le {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    (hft : Algebra.FiniteType ℂ A) (m : Ideal A) [m.IsMaximal]
    (hfree : Module.Free
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m))
      (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime m)) (Localization.AtPrime m)
        ⊗[Localization.AtPrime m]
        Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)))
    (hdim : ((Module.finrank A (KaehlerDifferential ℂ A) : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime m))
    (hnr : ¬ IsRegularLocalRing (Localization.AtPrime m)) :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R], Algebra.FiniteType ℂ R →
      Module.Free R (Derivation ℂ R R) → Algebra.Smooth ℂ R := by
  intro h
  obtain ⟨R, _, _, _, hft', hfree', hns'⟩ := exists_global_of_local hft m
    (free_derivation_localization_of_completion hft m hfree)
    (not_formallySmooth_of_not_isRegularLocalRing_of_le hft m hdim hnr)
  exact hns' (h R hft' hfree')

/-- The reduction is lossless: the negated global statement is equivalent to the classical local
statement that is left open in `core_local` below. -/
theorem negated_global_iff_local :
    (¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R], Algebra.FiniteType ℂ R →
      Module.Free R (Derivation ℂ R R) → Algebra.Smooth ℂ R) ↔
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℂ A) (m : Ideal A)
      (_ : m.IsPrime), Algebra.FiniteType ℂ A ∧
      Module.Free (Localization.AtPrime m)
        (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ∧
      ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  constructor
  · intro h
    by_contra hcon
    apply h
    intro R _ _ _ hft hfree
    by_contra hns
    obtain ⟨m, hm, hmfree, hmns⟩ := exists_local_of_global hft hfree hns
    exact hcon ⟨R, inferInstance, inferInstance, inferInstance, m, hm, hft, hmfree, hmns⟩
  · rintro ⟨A, _, _, _, m, _, hft, hfree, hns⟩ h
    obtain ⟨R, _, _, _, hft', hfree', hns'⟩ := exists_global_of_local hft m hfree hns
    exact hns' (h R hft' hfree')

/-- Closed point form of the lossless reduction: the prime can be taken maximal. -/
theorem negated_global_iff_local_maximal :
    (¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R], Algebra.FiniteType ℂ R →
      Module.Free R (Derivation ℂ R R) → Algebra.Smooth ℂ R) ↔
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℂ A) (m : Ideal A)
      (_ : m.IsMaximal), Algebra.FiniteType ℂ A ∧
      Module.Free (Localization.AtPrime m)
        (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ∧
      ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  constructor
  · intro h
    by_contra hcon
    apply h
    intro R _ _ _ hft hfree
    by_contra hns
    obtain ⟨m, hm, hmfree, hmns⟩ := exists_local_maximal_of_global hft hfree hns
    exact hcon ⟨R, inferInstance, inferInstance, inferInstance, m, hm, hft, hmfree, hmns⟩
  · rintro ⟨A, _, _, _, m, _, hft, hfree, hns⟩ h
    obtain ⟨R, _, _, _, hft', hfree', hns'⟩ := exists_global_of_local hft m hfree hns
    exact hns' (h R hft' hfree')

/-- CORE (open, not proved here): the classical local form of the negated conjecture. There is
a finitely generated complex domain A and a prime m such that the local ring of A at m has a
free derivation module but is not formally smooth over the complex numbers. Theorem 1.1 of the
manuscript cited in the header would provide this (a singular normal affine surface with free
tangent sheaf). By `exists_global_of_local` it implies the negated target. -/
lemma core_local :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℂ A) (m : Ideal A)
      (_ : m.IsPrime), Algebra.FiniteType ℂ A ∧
      Module.Free (Localization.AtPrime m)
        (Derivation ℂ (Localization.AtPrime m) (Localization.AtPrime m)) ∧
      ¬ Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  sorry

/-- A global counterexample, obtained from the local core by shrinking. -/
theorem counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R),
      Algebra.FiniteType ℂ R ∧ Module.Free R (Derivation ℂ R R) ∧ ¬ Algebra.Smooth ℂ R := by
  obtain ⟨A, _, _, _, m, _, hft, hfree, hns⟩ := core_local
  exact exists_global_of_local hft m hfree hns

end OMA.ZL

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_zariski_lipman_conjecture.main) := by
  intro h
  obtain ⟨R, _, _, _, hft, hfree, hns⟩ := OMA.ZL.counterexample
  exact hns (h R hft hfree)
