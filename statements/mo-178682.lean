import Mathlib

/-!
# Multiplicity equal to the product of the degrees forces a regular sequence

Source: https://mathoverflow.net/questions/178682

Let `R = k[x_1, ..., x_n]` with `k` a field, and let `I = (f_1, ..., f_r)` with each `f_i`
homogeneous of degree `d_i ≥ 2`. The question asks whether `mult(R / I) = d_1 ⋯ d_r` implies
that `(f_1, ..., f_r)` is an `R`-regular sequence. The answer on MathOverflow says yes
(Bourbaki, Commutative Algebra VIII, §7, exercise 4). We state that implication.

Conventions.
* `R` is `MvPolynomial (Fin n) k`, `k` any field, `n`, `r` any natural numbers.
* `f_i` has degree `d_i` means: `f_i` is homogeneous of degree `d_i` and `f_i ≠ 0`.
* The Hilbert function of `R / I` is `H(s) = dim_k (R / I)_s`, where `(R / I)_s` is the image
  of the degree `s` homogeneous polynomials in `R / I` (as `I` is homogeneous this is the
  degree `s` graded piece).
* Multiplicity. If `D` is the Krull dimension of `R / I` and `Q` is the numerator of the
  Hilbert series, `HP(z) = Q(z) / (1 - z)^D`, then `mult(R / I) = Q(1)`. Equivalently (and
  this also covers the case `D = 0`, where `mult = dim_k (R / I)`), with
  `S(t) = H(0) + ... + H(t)` one has `D! * S(t) / t^D → mult(R / I)` as `t → ∞`; for `D > 0`
  this is the same as `LC(P) * (D - 1)!` with `P` the Hilbert polynomial, as in the question.
  So `mult(R / I) = m` is formalized as: the Krull dimension of `R / I` is a natural number
  `D` and `D! * S(t) / t^D` tends to `m` in `ℝ`.
* `R`-regular sequence is Mathlib's `RingTheory.Sequence.IsRegular` for the list
  `[f_1, ..., f_r]` acting on `R` itself.
-/

namespace OMA.S_mo_178682

open MvPolynomial

/-- The Hilbert function of `R / I`: the `k`-dimension of the image of the homogeneous
polynomials of degree `s` in the quotient `R / I`. -/
noncomputable def hilbertFn (k : Type*) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (s : ℕ) : ℕ :=
  Module.finrank k
    ((homogeneousSubmodule (Fin n) k s).map (Ideal.Quotient.mkₐ k I).toLinearMap)

/-- The cumulative Hilbert function `S(t) = H(0) + ... + H(t)`. -/
noncomputable def hilbertSum (k : Type*) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (t + 1), hilbertFn k n I s

/-- `mult(R / I) = m`: with `D` the Krull dimension of `R / I`, `D! * S(t) / t^D → m`. -/
def MultEq (k : Type*) [Field k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)) (m : ℝ) :
    Prop :=
  ∃ D : ℕ, ringKrullDim (MvPolynomial (Fin n) k ⧸ I) = (D : WithBot ℕ∞) ∧
    Filter.Tendsto
      (fun t : ℕ => (D.factorial : ℝ) * (hilbertSum k n I t : ℝ) / (t : ℝ) ^ D)
      Filter.atTop (nhds m)

theorem main :
    ∀ (k : Type) [Field k] (n r : ℕ) (f : Fin r → MvPolynomial (Fin n) k) (d : Fin r → ℕ),
      (∀ i, (f i).IsHomogeneous (d i) ∧ f i ≠ 0 ∧ 2 ≤ d i) →
      MultEq k n (Ideal.span (Set.range f)) (∏ i, (d i : ℝ)) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn f) := by
  sorry

end OMA.S_mo_178682
