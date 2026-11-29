# Relay notes for EisenbudGreenHarris.eisenbud_green_harris (prize: )


## Leg 2: fable  (08:56, 13 min, ended: exit)
File stats: proved lemmas 218, sorries 1, lines 9890 (was 0 / 1 / 9)
# notes_fable: EisenbudGreenHarris.eisenbud_green_harris (leg 2, fable, 29 Nov 08:42-08:57)

RESULT: STALLED. One sorry left = the genuinely open part of the conjecture.

## Status of the target
- Target = FULL Eisenbud-Green-Harris conjecture over ANY field k, any c <= n, monotone degrees.
  Defs checked (FormalConjecturesForMathlib/RingTheory/MvPolynomial/LexPlusPowers.lean): faithful,
  standard convention (x_0 lex-largest, pure powers on the first c variables). A regular sequence
  forces f_i != 0. No loophole found.
- OPEN in general. openai/math family 200 is a paper only (char 0, degrees >= 2), NO Lean
  (ext/openai-math/preprints/Commuting-Division-Coefficient-Forms-...; nothing on EGH in
  ext/openai-math/lean). Positive characteristic stays open even granting that paper.
- The inherited file was the bare stub (one sorry, zero lemmas).

## What is in the proofs file now (v4, direct lake env lean: exit 0, only warning = the sorry)
- 521756 bytes (lint cap 512 KiB = 524288: about 2.5 KB of room left).
- 12 imports + CREDIT header + namespaces CL, BC, KL, GM, RM, CDS copied unchanged from the merged
  caviglia_deStefani proof (Pedro Bessa @nijv, PR #10906; CL part from David Ganz @Dugongue,
  PR #3659) + own part:
  - EGHPort.exists_ideal_ge_purePowers_of_not_grow  (THE ONLY SORRY)
  - OMA.solution (compiled): by_cases on the growth condition
      grow      => CDS.caviglia_deStefani_main (covers every c <= 2, growth is vacuous there)
      not grow  => 3 <= c proved, then core J + CL.clements_lindstrom_main.
- lint: only error is forbidden sorry. NOTE lint forbids the word attribute: the graded instance
  is supplied by letI inside the hI binder (see the open lemma), do not add attribute lines.

## Exact remaining gap (statement of the sorry)
Given 3 <= c <= n, d monotone with NOT (forall i >= 2, sum_{j<i} (d j - 1) <= d i), I homogeneous,
f regular sequence of forms of degrees d in I:
  exists J, purePowersIdeal hc d <= J and forall e, hilbertFunction I e = hilbertFunction J e.
(J need not be homogeneous or monomial: CL.clements_lindstrom_main takes any ideal.)
This is exactly the open content of EGH beyond Caviglia-De Stefani; no known proof to port.

## Backups in .oma/scratch
- egh_fable_verified_v4.lean = proofs file.
- egh_fable_verified_v2.lean (126 KB, CL port only, PR #3659): extra compiled own lemmas
  ne_zero_of_isRegular, hilbertFunction_pos_of_mem, X_pow_mem_of_isLexIdeal_of_pos,
  exists_ideal_ge_purePowers_of_le_one (c <= 1 via Macaulay). Redundant with the CDS port and
  left out of v4 only because of the size cap.

## Dead ends / do not repeat
- No Lean source for the general case anywhere (upstream PRs, openai/math, plby): do not search again.
- Known cases not formalised anywhere: quadrics with c <= 5 (Gunturkun-Hochster), products of
  linear forms (Abedelfatah). Each is a research-paper port, not a 20-minute leg.
- Do not call tools2/oma_check.sh while the sorry is there (lint rejects at once; remote queue can
  block for minutes). Direct compile takes about 70 s for this file.
