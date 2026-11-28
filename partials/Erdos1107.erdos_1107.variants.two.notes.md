# Relay notes for Erdos1107.erdos_1107.variants.two (prize: )


## Leg 1: gemini  (16:20, 3 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_gemini.lean)

## Leg 2: codex  (17:15, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: opus  (17:28, 2 min, ended: exit)
File stats: proved lemmas 6, sorries 1, lines 67 (was 0 / 1 / 10)
# notes_opus: Erdos1107.erdos_1107.variants.two (Heath-Brown 1988, sums of three 2-full numbers)
Approach: glue OMA.solution to a single core lemma: eventually n = q^3 x^2 + y^2 + z^2.
Compiled (lake env lean, only sorry is core): full_sq, full_mul, full_cube_mul_sq, of_three, four_mul, OMA.solution glue.
Remaining gap: OMA.E1107two.core (the ternary local-global step). This is Heath-Brown / Blomer theta-series uniformity
(same as H2 of the merged reduction reductions/Erdos1107.erdos_1107.variants.two.R1.lean; H1 = Chebyshev 7 mod 8 is merged).
Dead ends: Mathlib has NO Legendre three-squares theorem (grep three_sq: none), so even the n != 4^a(8b+7) case is out of reach.
Elementary mod-8 tricks fail: n = 7 mod 8 needs an odd non-square 2-full term (27, 125, 343, ...); the remaining two terms
then need a sum-of-two-squares (binary) representation, i.e. sieve. Forms x^2+y^2+8z^2 and x^2+y^2+2z^2 (z even) miss 7 mod 8.
x^2+y^2+27z^2 is not known regular; proving regularity is infeasible anyway.

## Leg 1: gemini  (14:36, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 170, sorries 1, lines 2707 (was 164 / 0 / 2599)
# notes_gemini: Erdos1107.erdos_1107.variants.two (Heath-Brown 1988 / Blomer 2004)

## Summary of Changes
1. Repaired broken starting file: `proofs/Erdos1107.erdos_1107.variants.two.lean` had been overwritten with a copy of `Erdos1107.erdos_1107.variants.two.R1.H1.lean` (wrong first line / import `OMAReductions.R_Erdos1107_erdos_1107_variants_two_R1` and wrong target `OMA.R_Erdos1107_erdos_1107_variants_two_R1.H1`).
2. Fixed line 1 to `import FormalConjectures.ErdosProblems.«1107»` and set the exact target `theorem OMA.solution : type_of% @Erdos1107.erdos_1107.variants.two`, keeping the entire 2590-line sorry-free Chebyshev 7-mod-8 proof (`OMA1107AP.main`) and adding the `R1` local-solubility + prime-selection glue (`OMA1107Two`).
3. Verified with `lake env lean`, the `tools/check.sh` statement guard (`example : type_of% @_root_.Erdos1107.erdos_1107.variants.two := _root_.OMA.solution`), `#print axioms OMA.solution` (`[propext, sorryAx, Classical.choice, Quot.sound]`), and `tools/lint.py` (only error: `forbidden: 'sorry'`).

## Compiled Lemmas (0 sorries)
- `PNTX_Base`, `PNTX_Sobolev`, `PNTX_Fourier`, `PNTX_Smooth`, `PNTX_Wiener`: Wiener-Ikehara Tauberian theorem (`WienerIkeharaTheorem'`, `vonMangoldt_cheby`).
- `OMA1107AP.weakAP`, `OMA1107AP.bound_cumsum`, `OMA1107AP.main`: `∀ᶠ x : ℝ in atTop, x / 8 ≤ ∑ p ∈ ((Icc 1 ⌊x⌋₊).filter fun p => p.Prime ∧ p % 8 = 7), Real.log p`.
- `OMA1107Two.two_test`, `OMA1107Two.odd_test`, `OMA1107Two.small_prime`, `OMA1107Two.square_full`, `OMA1107Two.cube_square_full`, `OMA1107Two.of_three`, and `OMA.solution` (modulo `OMA1107Two.ternary_local_global`).

## Exact Remaining Gap (1 sorry)
- `OMA1107Two.ternary_local_global` (equivalent to `R1.H2`): for all large `n` and any odd prime `q ≤ 16 * Real.log n` with `¬ q ∣ n` such that `q^3 * x^2 + y^2 + z^2 = n` is primitively soluble mod `8` and mod every odd prime `p`, there exist `x y z : ℕ` with `q^3 * x^2 + y^2 + z^2 = n`.
- Blocker: Proving this uniform ternary local-to-global theorem (Blomer 2004, Acta Arith. 114, 1-21; or Heath-Brown 1988 / Duke-Schulze-Pillot 1990) requires deep analytic number theory missing from Mathlib: half-integral weight (3/2) modular forms and theta-series decomposition `θ_Q = E_Q + f_Q`, Siegel's mass formula, Siegel's ineffective lower bound `L(1, χ) ≫_ε D^(-ε)`, and Iwaniec (1987) / Duke (1988) / Blomer (2004) cusp-form Fourier coefficient bounds (Shimura lift, Petersson/Kuznetsov trace formula, Kloosterman/Salié sums, Weil bound, subconvexity).

## Dead Ends / Structural Notes
- Checked `Erdos1107.SumOfRPowerful` and `Nat.Full`: faithful formalization (no misformalization shortcut).
- Any sum of 3 squarefull numbers equal to `n ≡ 7 (mod 8)` must have at least one summand `b^3 a^2` with `b ≥ 3` odd squarefree, `b ≢ 1 (mod 8)` (so `b^3 ≥ 27`). No diagonal positive-definite ternary quadratic form with such squarefull coefficients is regular / class number 1 (all miss small locally represented integers such as `7` or `23`).
- Note for future work on `R2.H1`: Mathlib DOES have `Nat.forall_exists_prime_gt_and_modEq` (Dirichlet's theorem on primes in AP) and `legendreSym.quadratic_reciprocity`, so Legendre's three-square theorem (`n ≠ 4^a(8b+7) → ∃ x y z, x^2 + y^2 + z^2 = n`) IS provable via Ankeny's 3x3 determinant-1 matrix + Hermite reduction; however, that still leaves `n ≡ 7 (mod 8)` blocked on the same analytic ternary local-to-global theorem.
