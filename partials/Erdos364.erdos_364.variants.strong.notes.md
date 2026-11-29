# Relay notes for Erdos364.erdos_364.variants.strong (prize: )


## Leg 2: fable  (09:53, 9 min, ended: exit+limit)
File stats: proved lemmas 28, sorries 1, lines 578 (was 16 / 1 / 305)
# Fable relay leg 2: Erdos364.erdos_364.variants.strong (29 Nov 2026)

Status: proofs file compiles by direct compile (about 7 s) with ONE sorry = OMA.core.
Not acceptable to the checker (sorry). Sorry count did not drop (1 before, 1 after): the target is open.
Backups: .oma/scratch/e364_strong_before_fable.lean (inherited, did not compile),
.oma/scratch/e364_strong_fable_v1_compiled.lean (plain triple core), .oma/scratch/e364_strong_fable_v2.lean (distinct
squarefree parts), .oma/scratch/e364_strong_fable_v3.lean (canonical square times cube form),
.oma/scratch/e364_strong_fable_v4.lean (= current proofs file, adds core_of_target).

## Facts
- Statement is faithful: real subtraction, standard Powerful (2-full, 0 and 1 count), exponent c > 0 real. No loophole.
- The target is an OPEN conjecture (Erdos 1976). It implies that only finitely many triples of consecutive
  powerful numbers exist, which is open (Erdos problem 364). Nothing unconditional is known for the gap
  n_{k+2} - n_k beyond 2. Do not expect a sorry-free file.
- The inherited leg-1 file did NOT compile: its import had been swapped, so
  OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1.H3 was undefined (4 errors). Fixed by copying
  that def into the file (credited in the CREDIT header).

## What compiles now (all of it, one sorry)
- Inherited quartic-Pell lemmas (AlexTAC): cube_kernel, coprime_neighbors, pell_mod_eight, pell_mod_three,
  root_mod_nine, main, nonsquare_of_kernel, recover_factors, fundamental_case_iff.
  They are NOT connected to OMA.solution (deep sub-branch R1.H3.R1.H1.R1.H3.R1 of the no-triple leaf).
- New namespace OMA.E364Strong:
  infinitely_many_powerful, below_power_of_two, small_starts (dk8827 R1, PR 4717),
  def TripleGap, all_powerful_triples (TripleGap gives the gap for all triples),
  same_weight_gap, root_lt_of_lt_pow (Alewawa, PR 8658),
  squarefree_part_dvd (powerful n = x^2 s with s squarefree gives s | x; own, same argument as cube_kernel),
  def Core, tripleGap_of_core (Core -> TripleGap, unconditional: window c > 2a and repeated
  squarefree part both give gap > sqrt a), core_of_triples (all-triples gap -> Core),
  core_of_target (target -> Core, via Nat.count / Nat.nth_count), main : Core -> target.
  So Core <-> target is fully formal: the open lemma loses nothing and is not degenerate.
- OMA.solution := OMA.E364Strong.main OMA.core.

## Exact remaining gap (OMA.core : OMA.E364Strong.Core)
exists e > 0 and N such that
  (1) for all powerful a < b < c with N <= a, c <= 2a, written a = x^2 s, b = y^2 t, c = z^2 u with
      s, t, u squarefree and PAIRWISE DISTINCT and s | x, t | y, u | z (so a = (x/s)^2 s^3 etc.):
      (a:R)^e < c - a, and
  (2) no a < N has a, a+1, a+2 all powerful.
Formally equivalent to the target (main + core_of_target). (1) is what abc gives; (2) for a concrete N is a finite check, but N comes from (1).

## How to test
cd /workspace/left-to-solve/repo/.oma/formal-conjectures && timeout 900 lake env lean ABSOLUTE_PATH_TO_FILE
Do not call oma_check.sh while the file has a sorry (lint rejects before compiling; remote queue can block).

## Dead ends
- No unconditional route: even c - a >= 3 for all large a is open. abc gives it conditionally only.
- The merged reductions R1 (H1 non-AP, H2 AP, H3 no triple) and their children all end in open leaves
  (abc-type bounds, Cohn quartic Pell cases, fundamental-solution exclusions). Inlining more of that
  chain cannot remove the sorry; it only multiplies open leaves.
- A finite check (OEIS A076445 to 7.38e28, or the 1e15 Lean check on GitHub) does not help: the
  statement is asymptotic.
