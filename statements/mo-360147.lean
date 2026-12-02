import Mathlib

/-!
# Pointwise almost everywhere convergence of spherical harmonic expansions

Source: https://mathoverflow.net/questions/360147

Every square-integrable function `f` on the unit sphere `S²` has a Laplace series
`f = ∑_{ℓ ≥ 0} ∑_{m = -ℓ}^{ℓ} f_ℓ^m Y_ℓ^m`, where `Y_ℓ^m` are the (orthonormal) Laplace
spherical harmonics and `f_ℓ^m = ⟨f, Y_ℓ^m⟩`; the partial sums
`S_N f = ∑_{ℓ ≤ N} ∑_{m} f_ℓ^m Y_ℓ^m` converge to `f` in `L²`. The question asks whether
the partial sums `S_N f` also converge to `f` pointwise almost everywhere, for every
square-integrable `f`.

Conventions chosen here.
* The sphere is `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with the measure
  `volume.toSphere`, a constant multiple of the surface measure `sin θ dθ dφ`; it has the
  same null sets and the same orthogonality relations, so `L²`, orthogonal projections and
  almost everywhere convergence are the same as for `sin θ dθ dφ`.
* Functions are complex valued, as the `Y_ℓ^m` are; `f` ranges over `L²(S²)`.
* The partial sum `S_N f` is the orthogonal projection of `f` onto the span of all
  `Y_ℓ^m` with `ℓ ≤ N` (this is exactly what `∑_{ℓ ≤ N} ∑_m ⟨f, Y_ℓ^m⟩ Y_ℓ^m` is, as the
  `Y_ℓ^m` are orthonormal). By the classical description of spherical harmonics, this span
  is the space of restrictions to `S²` of complex polynomials in `x, y, z` of total degree
  at most `N` (spherical harmonics of degree `ℓ` are the restrictions of harmonic homogeneous
  polynomials of degree `ℓ`, and every polynomial of degree `≤ N` restricts to a sum of
  such with `ℓ ≤ N`). We use this polynomial description, which avoids choosing a basis
  `Y_ℓ^m`.
* Since `L²` elements are classes of functions, pointwise convergence is stated for the
  canonical representatives; as there are countably many partial sums, almost everywhere
  convergence does not depend on the choice of representatives.
-/

namespace OMA.S_mo_360147

open MeasureTheory Filter Topology

/-- The unit sphere `S²` in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The rotation invariant finite measure on `S²` (a constant multiple of the surface
measure). -/
noncomputable abbrev μ : Measure S2 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The `i`-th coordinate function on `S²`, as a continuous complex valued function. -/
def coord (i : Fin 3) : C(S2, ℂ) :=
  ⟨fun x => (((x : EuclideanSpace ℝ (Fin 3)) i : ℝ) : ℂ), by fun_prop⟩

/-- A complex polynomial in `x, y, z`, viewed as an element of `L²(S²)` via restriction. -/
noncomputable def polyToL2 : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap ∘ₗ
    (MvPolynomial.aeval coord).toLinearMap

/-- The span of the spherical harmonics `Y_ℓ^m` with `ℓ ≤ N`, i.e. the restrictions to `S²`
of the polynomials of total degree at most `N`. -/
noncomputable def harmUpTo (N : ℕ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (MvPolynomial.restrictTotalDegree (Fin 3) ℂ N).map polyToL2

instance (N : ℕ) : FiniteDimensional ℂ (harmUpTo N) := by
  unfold harmUpTo
  infer_instance

/-- The `N`-th partial sum `∑_{ℓ ≤ N} ∑_{m = -ℓ}^{ℓ} f_ℓ^m Y_ℓ^m` of the Laplace series of `f`. -/
noncomputable def partialSum (N : ℕ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (harmUpTo N).starProjection f

theorem main : ∀ f : Lp ℂ 2 μ,
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (partialSum N f : S2 → ℂ) x) atTop (𝓝 ((f : S2 → ℂ) x)) := by
  sorry

end OMA.S_mo_360147
