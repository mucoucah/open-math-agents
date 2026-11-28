# Relay notes for KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one (prize: )


## Leg 1: gemini  (11:03, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 22, sorries 1, lines 1248 (was 0 / 1 / 10)
# Handover Notes (Gemini Leg 1): KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one

## Problem
Prove `KaplanskyUInvariant.u_invariant_values.variants.two_pow_add_one`:
`∀ (r : ℕ), 3 ≤ r → IsUInvariant (2 ^ r + 1)`.
This is Vishik's theorem (2009, *Fields of u-invariant 2^r + 1*), generalizing Izhboldin's theorem (2001, r = 3, u = 9).

## Assessment of Difficulty
Every known proof of Vishik's theorem for r >= 3 (and even Izhboldin's theorem for r = 3) requires deep algebraic-geometric machinery absent from Mathlib (algebraic cobordism, Vishik symmetric operations, Chow groups/motives of quadrics, Steenrod operations, or Milnor K-theory + Merkurjev index reduction + Rost's theorem on H^3).

## Approach (Uniform Concrete Merkurjev Tower Construction)
Instead of leaving an empty file, we formalize the ENTIRE algebraic and model-theoretic framework uniformly for all r >= 3 (with zero sorries in all infrastructure), isolating a single mathematically true, concrete remaining hole:
1. `IterRatFunc (n : ℕ)` = Q(t_0, ..., t_{n-1}) with `Field`, `CharZero`, `Countable`.
2. `genericDiag (n : ℕ) : Fin n → IterRatFunc n` with all entries nonzero and a complete elementary proof of anisotropy (via even/odd `natDegree` induction).
3. `QuadricFuncField K b hb` for any field K (`NeZero (2 : K)`), m >= 2, and non-degenerate `b : Fin (m + 1) → K`: constructed concretely as `QuadraticAlgebra R d 0` over `R = IterRatFuncOver K (m - 1)` where `d = -b_{m-1}^{-1} * (b_m + sum_{j<m-1} b_j X_j^2)`. Proved: `d` is not a square in `R` (so `QuadricFuncField` is a `Field`), `Countable`, `NeZero 2`, canonical `quadricMap : K →+* QuadricFuncField K b hb`, and `quadricMap ∘ b` is isotropic.
4. `QuadricTower`: inductive predicate for finite towers of `QuadricFuncField` extensions of non-degenerate (2^r + 2)-forms starting from `IterRatFunc (2^r + 1)`.
5. General direct-limit field + Cantor-dovetailing Merkurjev tower for arbitrary `n >= 2`, plus orthogonal diagonalization reduction to `IsGreatest (anisotropicDims F) n`.
6. Single remaining sorry: `vishik_generic_anisotropic_in_tower` (Vishik 2009, Theorem 4.1 / Corollary 5.2): for r >= 3, `genericDiag (2^r + 1)` remains anisotropic along any `QuadricTower (2^r + 1)`.

## Status
- Starting implementation and verifying Mathlib APIs.
