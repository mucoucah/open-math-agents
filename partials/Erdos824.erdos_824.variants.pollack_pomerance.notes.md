# Relay notes for Erdos824.erdos_824.variants.pollack_pomerance (prize: )


## Leg 2: codex  (16:22, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: gemini  (11:23, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 12, sorries 1, lines 615 (was 0 / 1 / 10)
# Handover Notes: Erdos824.erdos_824.variants.pollack_pomerance

## Core Strategy (Fits well under 512 KiB, NO Siegel-Walfisz, NO PNT, NO complex analysis!)

Every known unconditional proof of `h(x)/x -> infty` uses smooth shifted primes `P = {p <= X : P^+(p+1) <= X^beta}` with `|P| >= X^(1-eps)` and `beta < 1/2`.

### Key Breakthrough 1: Sharpened Pollack-Pomerance Reduction (needs ONLY `beta < 1/2`, not `4/13 < 1/3`)
- Steve Digital's `reductions/Erdos824.erdos_824.variants.pollack_pomerance.R1.lean` required `beta = 4/13 < 1/3` only because `cancel_count` bounded subsets of size `<= t` by `(P.card + 1)^t` instead of `sum_{j <= t} P.card.choose j` (which is `<= (t+1) * (e * P.card / t)^t`, saving a factor of `k^t`).
- Using the sharp subset count `binom(|P|, j)` for BOTH bad pairs (`|S ∩ T| > d`, so `|T \ S| < k - d`) and good pairs (`|S ∩ T| <= d`), with `k` primes `<= X`, `Y = X^beta <= log x / (log log x)^2`, `n = |P| >= X^(1 - eps)`, `L = n / k ~ X^(1 - eps - beta)`:
  - `T.card = binom(n, k) >= (n/k)^k = x^(1 - eps - beta)`
  - `V.card <= (log_2(x^2) + 2)^(Y+1) = x^(o(1))`
  - `F.card >= T.card / V.card = x^(1 - eps - beta - o(1))`
  - `bad.card <= F.card * 2^k * sum_{j < k-d} binom(n, j) = F.card * x^((1-theta)(1-eps-beta) + o(1)) << F.card^2` for any `theta > 0`
  - `good.card <= (2 h(x) + 1) * sum_{j <= d} binom(n, j) = (2 h(x) + 1) * x^(theta(1-eps-beta) + o(1))`
  - Need `2(1 - eps - beta) > 1 + theta(1 - eps - beta)`, which holds for ANY `beta < 1/2` (e.g., `beta = 1/2 - 1/100000`, `eps = 1/1000000`, `theta = 1/1000000`)!

### Key Breakthrough 2: Smooth Shifted Primes for `beta = 1/2 - delta` WITHOUT Siegel-Walfisz or PNT (~410 KiB total!)
- Full Bombieri-Vinogradov in `ElliottHalberstamConjecture.*` is 823 KiB stripped, which EXCEEDS the 512 KiB single-file cap (`tools/lint.py`).
- HOWEVER, 379 KiB of that is Siegel-Walfisz/PNT (`R1.H1.R1.H2.R1.H1.lean`), which handles small primitive conductors `2 <= r <= (log x)^B`.
- We ELIMINATE Siegel-Walfisz completely by taking moduli `d = q_1 * q_2` where `q_1, q_2` are primes in `[x^(1/4 - delta_1), C * x^(1/4 - delta_1)]` (with `delta_1` tiny, say `1/200000`, so `d in [x^(1/2 - 2*delta_1), C^2 * x^(1/2 - 2*delta_1)]`)!
  - Every nonprincipal character mod `d = q_1 * q_2` has primitive conductor `r in {q_1, q_2, q_1*q_2}`, ALL of which are `>= x^(1/4 - delta_1)`!
  - So we ONLY need `BombieriVinogradov.VaughanMeanValue.vaughanMeanValue` from `proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.R1.H2.R1.H2.lean` (356 KiB, already verified!) plus the per-modulus character orthogonality & induction lemma (~20 KiB from `...R1.H1.R1.H1.lean`)!
  - By dyadic splitting on `vaughanMeanValue`, the nonprincipal error summed over `d = q_1 * q_2` is `O((log x)^5 * (x / Q_1 + x^(5/6) + sqrt(x) * Q_2)) = O(x^(1 - delta_1) (log x)^5)`, which has a POWER SAVING over the main term `psi(x) * sum_{d in E} 1/phi(d) >= c_0 * x / (log x)^2` (using ONLY Mathlib's Chebyshev lower bound for `psi(x)`, NO PNT!).
  - To force `P^+(p + 1) <= x^beta` (with `beta = 1/2 - delta_2`), any bad prime `p <= x` with `d | (p + 1)` and `P^+(p + 1) > x^beta` writes `p + 1 = d * m * q` with `q > x^beta` prime and `m <= 2 * x^(2*delta_1 + delta_2)`.
  - For each `(d, m)`: if `2 
mid d*m`, at most 2 primes `q` have `d*m*q - 1` prime; if `2 | d*m`, apply a self-contained ~150-line 2D Selberg upper-bound sieve (`z = N^(1/4)`, `omega(p) = 1` if `p | a`, `2` if `p 
mid a`, `|lambda_r| <= 1` in 5 lines, `G(z) >= (1/4)*(phi(a)/a)*(log sqrt(z))^2` in 10 lines) giving `B(x, d, m) <= 300 * (x / (phi(d) * phi(m))) / (log N)^2`.
  - Summing `1/phi(m)` over `m <= 2 * x^(2*delta_1 + delta_2)` gives `<= 4*(2*delta_1 + delta_2)*log x + O(1)`. Choosing `delta_1, delta_2` small enough makes the bad sum `< (c_0 / 4) * x / phi(d)`, strictly less than half the main term!
  - Each surviving prime `p <= x` is counted at most `tau(p+1) <= x^(eps/2)` times by `d = q_1 * q_2 | (p + 1)` (actually EVEN SIMPLER: `p + 1` has at most `4` prime factors `>= x^(1/4 - delta_1)`, so AT MOST `binom(4, 2) = 6` pairs `{q_1, q_2}` can divide `p + 1`!! NO DIVISOR BOUND NEEDED — MULTIPLICITY IS AT MOST 6!!).
  - Wait: multiplicity `<= 6` gives `>= c * x / (log x)^3 >= x^(1 - eps)` DISTINCT primes `p <= x` with `P^+(p + 1) <= x^beta`!!

## Size Budget (Cap: 512 KiB)
- VaughanMeanValue (`...H2.R1.H2.lean`): 356 KiB
- Per-modulus character orthogonality (`...R1.H1.R1.H1.lean` subset): ~20 KiB
- 2D Selberg sieve + `sum 1/phi(m)`: ~15 KiB
- Chebyshev prime-interval supply + `H1_half` assembly: ~15 KiB
- Sharpened Pollack-Pomerance cancellation + scaling + `OMA.solution`: ~20 KiB
- Total: ~426 KiB < 512 KiB!

## Dead Ends Avoided
- Elementary `2^a * 3^b | sigma(n)` on all squarefree `n < x` only yields `N(x)/x <= h(x)/x + int_1^x h(t)/t^2 dt`, which proves `limsup h(x)/x = infty` (Erdos 1974), NOT `h(x)/x -> infty`.
- Copying full Bombieri-Vinogradov from `ElliottHalberstamConjecture.*` (823 KiB stripped) exceeds the 512 KiB single-file cap.
- `Erdos824.erdos_824.variants.squarefree.R1.H1` (`beta < 1/4` for all `delta > 0`) is an OPEN conjecture; do NOT try to prove it.

## Current Status
- Starting implementation of the sharpened Pollack-Pomerance reduction (`cancel_count_sharp`, `smooth_values`, `scale_selection`, and `main`) in `proofs/Erdos824.erdos_824.variants.pollack_pomerance.lean`.
