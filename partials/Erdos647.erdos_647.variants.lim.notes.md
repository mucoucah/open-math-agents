# Relay notes for Erdos647.erdos_647.variants.lim (prize: £25)


## Leg 2: fable  (11:05, 19 min, ended: exit)
File stats: proved lemmas 13, sorries 1, lines 279 (was 0 / 1 / 9)
# notes_fable.md  Erdos647.erdos_647.variants.lim (relay leg 2, fable, 29 Nov 2026, 10:47 to about 11:07)

## Status: PARTIAL, 1 sorry (count unchanged: 1 bare sorry before, 1 isolated open core now).
Last direct compile of proofs/Erdos647.erdos_647.variants.lim.lean: 11:03:14, rc=0, only warning = sorry at core_ge_three (line 248).
Checker verdict (PC, 711 s): rejected, lint: forbidden sorry (expected for a partial; nothing else flagged).
Target is a faithful Lean form of an OPEN Erdos-Selfridge conjecture (all in Nat, truncated subtraction, iSup over Fin n).
No loophole (re-audited: iSup over Fin 0 is 0, sup over Fin n is a finite max, truncation only hides negatives).
A full proof is not reachable: level M = 3 alone (f(n) >= 3 for all large n) would settle the main problem erdos_647 negatively.

## Approach in the proof file (namespace E647)
OMA.solution := E647.lim_of_cover E647.core, and everything hangs on ONE open pure-Nat lemma.
COMPILED (direct lake env lean, no errors):
  lim_of_cover   : (forall M, exists N, forall n >= N, exists m < n, n + M <= m + m.divisors.card) -> target
                   (tendsto_atTop + le_ciSup + sigma_zero_apply + omega)
  cover_of_lim   : the converse (exists_eq_ciSup_of_finite), so the cover form is EQUIVALENT to the target
  four_le_card_divisors_two_mul : 3 <= k -> 4 <= (2*k).divisors.card
  cover_two      : 8 <= n -> exists m < n, n + 2 <= m + m.divisors.card   (levels M <= 2; odd n: m = n-1, even n: m = n-2)
  five_le_card_divisors_four_mul : 3 <= k -> 5 <= (4*k).divisors.card
  cover_three_of_not_four_dvd : 11 <= n -> not (4 | n) -> exists m < n, n + 3 <= m + m.divisors.card
                   (side lemma, not used by the main chain; shows the open part of level 3 lies inside the class 4 | n; n = 10 is a true exception)
  four_le_card_divisors_three_mul (4 <= k), five_le_card_divisors_six_mul (2 <= k), seven_le_card_divisors_eight_mul (5 <= j)
  cover_three_of_not_twentyfour_dvd : 44 <= n -> not (24 | n) -> exists m < n, n + 3 <= m + m.divisors.card
                   (side lemma; cases n odd: m=n-1; n=2 mod 4: m=n-2; n=4 mod 8: m=n-4; n=1 mod 3: m=n-1; n=2 mod 3: m=n-2.
                    So the open part of level 3 lies inside the class 24 | n. Matches numerics: last n with f <= 2 is 24.)
  core           : all M, from cover_two (M <= 2, N = 8) and core_ge_three (M >= 3)
OPEN (the only sorry):
  core_ge_three (M) (hM : 3 <= M) : exists N, forall n >= N, exists m < n, n + M <= m + m.divisors.card

## Exact remaining gap
core_ge_three. For M = 3 it says only finitely many n satisfy erdos_647. Open problem, no known route.
Adversarial n: n = 0 mod lcm(1..z) with (n-j)/j prime for all j <= J(n) gives tau(n-j) = 2 tau(j) <= j+2.
Excluding this for ALL large n needs deterministic control of prime constellations of growing length.
Heuristic: P(f(n) <= K) is about C_K / n, so even the truth of the statement is borderline.

## How to test
The checker rejects at lint while a sorry is present, and the PC route can block for 10+ min: my 10:50
oma_check.sh call was picked up by the PC at 10:51 and had no verdict 10 min later. For a partial use only:
  python3 -I tools/lint.py proofs/Erdos647.erdos_647.variants.lim.lean data/catalog.json      (instant; only error = forbidden sorry)
  cd /workspace/left-to-solve/repo/.oma/formal-conjectures && timeout 600 lake env lean <abs path>   (6 to 50 s)
Backups: .oma/scratch/e647_lim_before_extra.lean (glue only), e647_lim_before_extra2.lean (plus 4-class lemma).

## Dead ends (do not repeat)
- Local/congruence obstructions: none (the forms (L/j)t - 1 are admissible at every prime).
- Multiples of highly composite M near n: tau(M) << M and the cofactor n/M - 1 can be prime; no deterministic gain.
- Residue-class lemmas (like cover_three_of_not_four_dvd) only remove easy classes; the class n = 0 mod lcm(1..z) always stays.
- Disproof: needs infinitely many prime constellations of growing length (beyond Dickson); hopeless.
- Numerics (memory erdos647-lim-dead-ends): no n > 24 with f(n) <= 2 up to 4e10; min f on [1e10,4e10] is 16.
- Related PRs: #88648 (Oceanswave) R1 is the same pure-Nat reformulation; #103898 (shakayami) proves only its glue H1.
  Its H2 is the whole conjecture. Do not spend a leg on H2 or on core_ge_three.


## UPDATE 11:05 (resume window): open core narrowed, still exactly 1 sorry
The only sorry is now E647.core_open:
  core_open (M) (hM : 3 <= M) : exists N, forall n >= N, (M = 3 -> 24 | n) -> exists m < n, n + M <= m + m.divisors.card
core_ge_three is now PROVED from core_open plus cover_three_of_not_twentyfour_dvd (N + 44).
So at level 3 only the class 24 | n is open; levels M >= 4 are open in full. Compiled 11:04:36 (scratch e647_lim_try3.lean, rc=0)
and copied to the proof file. Backup of the previous version: .oma/scratch/e647_lim_before_extra3.lean.
The gap is still the open conjecture; the sorry count cannot drop. RESULT for this leg: STALLED.

11:06 final check: proof file identical to scratch e647_lim_try3.lean, direct compile rc=0, exactly one sorry (E647.core_open). Leg ends STALLED on the open conjecture.
