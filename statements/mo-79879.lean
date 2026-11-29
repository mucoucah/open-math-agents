import Mathlib

/-!
# A large divisor of the product of prime powers in [p/2, p] in a prescribed residue class

Source: https://mathoverflow.net/questions/79879

For a prime `p` let `P(p)` be the product of all prime powers `q` (in the sense of Mathlib's
`IsPrimePow`, so `q = r ^ k` with `r` prime and `k ≥ 1`) lying in the closed interval
`[p/2, p]`, i.e. with `p ≤ 2 * q` and `q ≤ p`. The question asks whether, for large primes `p`,
there is a `d` with

1. `d ∣ P(p)`,
2. `log d` asymptotically equal to `p / 2`,
3. `d ≡ (p + 1) / 2 (mod p)`.

Since condition 2 is asymptotic, it only makes sense for a family of choices `d = d(p)`
indexed by the primes. We formalize the question as: there is a function `d : ℕ → ℕ` such that
for all sufficiently large primes `p`, `d p` divides `P(p)` and `d p ≡ (p + 1) / 2 (mod p)`
(here `(p + 1) / 2` is exact natural division, as `p` is odd), and such that
`Real.log (d p)` is asymptotically equivalent (`Asymptotics.IsEquivalent`) to `p / 2`
as `p → ∞` through the primes, i.e. along the filter `atTop ⊓ 𝓟 {p | p.Prime}`.
The values of `d` at non-primes are irrelevant.
-/

namespace OMA.S_mo_79879

open Filter Asymptotics

/-- The product of all prime powers `q` with `p / 2 ≤ q ≤ p`. -/
def primePowProd (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 1 p).filter (fun q => IsPrimePow q ∧ p ≤ 2 * q), q

theorem main : ∃ d : ℕ → ℕ,
    (∀ᶠ p in atTop, p.Prime → d p ∣ primePowProd p ∧ d p ≡ (p + 1) / 2 [MOD p]) ∧
    (fun p => Real.log (d p)) ~[atTop ⊓ 𝓟 {p : ℕ | p.Prime}] (fun p => (p : ℝ) / 2) := by
  sorry

end OMA.S_mo_79879
