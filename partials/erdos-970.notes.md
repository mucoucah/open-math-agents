# Relay notes for erdos-970 (prize: )


## Leg 2: fable  (23:03, 12 min, ended: exit)
File stats: proved lemmas 17, sorries 1, lines 413 (was 0 / 1 / 10)
# erdos-970 notes (fable relay leg 2, 2026-11-28 22:51 to 23:04 CT)

## Target
OMA.S_erdos_970.main: exists C, for all k >= 1, n > 0 with n.primeFactors.card <= k, every x : Int has
y with x <= y < x + C k^2 and Int.gcd y n = 1. This is Jacobsthal's conjecture h(k) = O(k^2), stated
faithfully. No loophole (n and x are universally quantified; C must be positive).
Best classical result is Iwaniec (k log k)^2, which is NOT enough.

## Approach
Only known route: OpenAI's claimed proof (openai/math family 021, paper of 25 Sep 2026).
Local copy: /workspace/left-to-solve/ext/openai-math/lean
- comparator statement: ComparatorChallenges/Jacobsthal.lean (IsJacobsthalBound, JacobsthalQuadratic)
- final theorem: OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean (erdos_970_quadratic)
- top glue: Conclusions/JacobsthalFromRootLower.lean (jacobsthal_of_source_root_lower)
We follow their top-level structure from the outside in and keep ONE sorry at the frontier.

## State of proofs/erdos-970.lean (413 lines)
COMPILES with exactly ONE sorry (direct lake env lean, 23:02 CT, 6 s; lint only complains about sorry).
Backup: .oma/scratch/e970_backup_pullback_2302.lean. CREDIT header for openai/math is in the file.
All in namespace OMA970, all COMPILED:
- defs IsJacobsthalBound, JacobsthalQuadratic (copied from the comparator)
- target_of_quadratic : JacobsthalQuadratic -> target          (own)
- quadratic_of_target : target -> JacobsthalQuadratic          (own; converse, not used by the main chain)
- copied from openai/math Conclusions/JacobsthalFinite.lean:
  exists_offset_one, prime_not_dvd_of_dvd_step, progression_prime_hit_unique,
  exists_coprime_progression, factorial_isJacobsthalBound (h(k) <= (k+1)*(k+1)!),
  exists_isJacobsthalBound, quadratic_of_eventually_quadratic, quadratic_iff_eventually_quadratic
  (only port fix: dite_eq_left does not exist in our Mathlib, use dif_pos)
- defs survivors Y z r (i < Y avoiding r p mod p for all primes p <= z; r : Nat -> Int),
  deleted Y z r q (survivors with q | i - r q); mem_survivors, mem_deleted           (own)
- isJacobsthalBound_of_sieve (large prime deletion, union bound over the <= k primes > z)   (own proof;
  statement adapted from openai/math Primes/LargePrimeDeletion.lean isJacobsthalBound_of_cutoff_estimates)
- deleted_card_le (pullback: for q prime > z, card (deleted Y z r q) <= card (survivors (Y/(z+1)+1) z r2)
  for some r2; own proof via i = i0 + q j, Bezout Int.gcdA; idea = openai exists_deletion_pullback)
- core_eventual (quadratic bound for all large k) := core_sieve + deleted_card_le + isJacobsthalBound_of_sieve
- core : JacobsthalQuadratic := quadratic_of_eventually_quadratic core_eventual
- OMA.solution := target_of_quadratic core

## Exact remaining gap (the only sorry)
theorem OMA970.core_sieve :
  exists C > 0, exists K, for all k >= K, 0 < k -> exists (Y z : Nat) (S R : Real),
    Y <= C k^2  and  0 <= R  and
    (for all r : Nat -> Int, S <= card (survivors Y z r))                  -- L: lower bound, run of length Y
    and (for all r : Nat -> Int, card (survivors (Y/(z+1)+1) z r) <= R)    -- U: upper bound, short run
    and k * R < S
In words: min over residue choices of the sifted count of a run of length Y exceeds k times the max
over residue choices of the sifted count of a run of length Y/(z+1)+1 (sieve by all primes <= z).
In the OpenAI proof: C = 1, Y = terminalY k <= k^2, z = terminalCutoff k = floor(k log k),
T = progressionLength Y z = Y/(z+1)+1 <= z, R = deletionBudget Y z = 255 * (1 + T / log T);
U = SquarefreeHarmonic.cutoffSurvivors_le_uniform_log (classical upper bound sieve, needs T <= z);
L + budget = hData in jacobsthal_of_source_root_lower (terminal_budget_separation, cutoff_lower_of_root_lower),
S = c * Y * smallEuler(floor(sourceW top)) / (sourceB top)^2. L is the new theorem (Y < z^2, beyond
the linear sieve limit) and is almost all of the 813 modules.
Their sets use Nat residues (i % p != residue p % p); ours use Int residues: residue p = (r p % p).toNat.

Size of what is missing (measured with .oma/scratch/closure970.py, list in closure970.txt): the import
closure of QuadraticBound.lean is 813 modules, 7.0 MB, 152184 lines, 110 double-quote characters,
46 private decls, and it imports NON-Mathlib libraries (patched forks, see lean/patches/*-lean4341.patch):
- PrimeNumberTheoremAnd.Erdos970.{Consequences, HadamardSupport, MertensClassical}
- StrongPNT.Erdos970.PNT5_Strong
- AbsorptionCutoff.Supercritical.RenewalApprox
Toolchain differs too: openai/math is Lean v4.34.1, our checker is v4.33.1.

## Dead ends / do not repeat
- Hand-proving core_sieve: it is the whole new theorem. Classical sieves do not reach it: in the OpenAI
  scales Y <= k^2 < z^2 (z = floor(k log k)), so log Y / log z < 2, where the linear sieve lower bound
  function vanishes (f(s) = 0 for s <= 2).
- Do NOT take R = Y/(z+1) + 1 (the trivial bound for the short run): that forces z > k log k and Y about
  z^2, which is only Iwaniec's (k log k)^2. The log saving in R (the short run is sifted too) is essential.
- Single-file port of the OpenAI proof inside a 20-minute leg: infeasible (7 MB, three external
  libraries incl. a strong PNT, version port, double-quote ban, sequential compile far above the
  1-3 min CI). It needs a dedicated multi-hour mechanical merge job (topological concat, wrap each
  file in a section, rename private clashes, rewrite notation strings) and a checker that tolerates a
  multi-hour compile.

## Next step for a later leg
- Splitting the sorry into U (classical: a run of length T <= z sifted by all primes <= z has at most
  255 * (1 + T / log T) survivors, any residues) and L (open core) is now a pure restatement; it raises
  the sorry count to 2 unless U is proved in the same leg (U needs a Selberg or large sieve upper bound;
  see openai SquarefreeHarmonic.cutoffSurvivors_le_uniform_log and check its closure with closure970.py).
- Or offer core_sieve as a reduction (H1 = U with explicit R, H2 = L with explicit Y, z, S).
