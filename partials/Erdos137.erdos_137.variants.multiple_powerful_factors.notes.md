# Relay notes for Erdos137.erdos_137.variants.multiple_powerful_factors (prize: )


## Leg 2: fable  (09:39, 7 min, ended: exit)
File stats: proved lemmas 225, sorries 1, lines 3658 (was 209 / 1 / 3302)
# fable leg 2 notes: Erdos137.erdos_137.variants.multiple_powerful_factors (29 Nov 2026)

## Approach
Glue = merged reduction R3 (Noctluxis, PR 3788) inlined into the proof file, with a CREDIT comment.
R3.main : H1 -> H2 -> target.
- H1 (k primes in (8191X/8192, X]) : PROVED in-file (inherited PNT port, theorem preleg_ported_OMA_solution_1).
- H2 (large starting points, n*T^2 < 16*(m+n), T = max (4n) (nth prime (n/8) - 1)) : the ONE sorry, theorem OMA.core.
- OMA.solution := R3.main preleg_ported_OMA_solution_1 OMA.core (no sorry of its own).

## What the inherited file was
OMA.solution was a bare sorry, the H1 statement referenced namespace
OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3 that was never defined in the file
(so the inherited file could not compile), and the Apache licence comment held 19 lines with
double-quote characters (forbidden). All three fixed by .oma/scratch/e137/build.py
(inherited copy: .oma/scratch/e137/inherited_backup.lean).

## What compiled
- .oma/scratch/e137/glue.lean (R3 block + H1 as sorry + OMA.core sorry + OMA.solution): compiles,
  only the two sorry warnings. So the glue and all R3 lemmas (block_eq, binomial_lower, binomial_upper,
  many_factors, unique_multiple, square_in_block, square_spacing, bad_count, small_primes_sparse,
  sparse_cutoff_range, small_prime_power_bound, medium_range, endpoint_prime, uniform_range, main) are fine.
- lint.py on the full file: the only error is forbidden sorry (quotes, imports, statement all pass).
- FULL FILE direct compile (lake env lean, 22 s, exit 0, 09:38): no errors. Warnings only: module
  docstring lint, two deprecation warnings (Set.mem_setOf_eq, lines 2883 and 2940), and
  declaration uses sorry at OMA.core (line 3653). So the whole PNT port, H1
  (preleg_ported_OMA_solution_1, OMA.PNT.h1, PrimeWindows137.*), the R3 block and OMA.solution are
  kernel-checked modulo the single sorry OMA.core. Log: .oma/scratch/e137/full_compile.log.
  Backup of this state: .oma/scratch/e137/e137_onesorry_ok_0938.lean.

## Exact remaining gap
theorem OMA.core : R3.H2, i.e. for fixed k, for all large n and all m > 0 with
n * T^2 < 16 * (m + n): k distinct primes p with p exactly dividing prod_{x in (m, m+n]} x.
This is the genuinely open part of the Erdos conjecture [Er82c] (m >> n^3 log^2 n): it needs that an
interval of length n at arbitrary height cannot consist almost entirely of numbers of the form
(n-smooth) * (powerful). No unconditional proof is known (abc / Granville-Langevin give it conditionally).
Upstream has no merged or open proof of R3.H2 either.

## Dead ends / do not repeat
- Do not call tools2/oma_check.sh while the file has a sorry (lint rejects before compiling, may queue for minutes).
  Use: python3 -I /workspace/left-to-solve/repo/tools/lint.py FILE /workspace/left-to-solve/repo/data/catalog.json
  and cd repo/.oma/formal-conjectures && lake env lean ABSOLUTE_PATH.
- The cofactor count of R3 (bad_count) cannot reach beyond m ~ n*T^2/16: for larger m the cofactor a in
  m < a p^2 <= m+n is no longer bounded by n/16. Sieve bounds do not help since all relevant primes exceed
  the interval length n.
- Loophole audit of the formal statement: none found (Ioc m (m+n), m > 0, card P = k, faithful).

## Status at end of leg (09:39)
Sorry count 1 (was 1, but the inherited file did not compile; now it does and the sorry is exactly R3.H2).
RESULT: STALLED. Blocker: OMA.core = R3.H2 (open Erdos conjecture for m >> n^3 log^2 n).
Next leg: nothing cheap is left. Only a real proof of R3.H2 (or a merged upstream proof of it to port
with credit) finishes the file. Check upstream for proofs/...multiple_powerful_factors.R3.H2*.lean first.
