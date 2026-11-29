# Relay notes for FlintCooksonHills.cookson_hills_series_converges (prize: )


## Leg 2: fable  (02:56, 19 min, ended: exit)
File stats: proved lemmas 55, sorries 1, lines 1071 (was 1 / 0 / 64)
# notes_fable: FlintCooksonHills.cookson_hills_series_converges (relay leg 2, 29 Nov 2026 ~02:40 CT)

## WARNING about the inherited file
The file handed over was NOT a partial for this target: it was a verbatim port of the sibling step
R1.H1.R1.H2 (first line import OMAReductions.R_..._R1_H1_R1, statement OMA.R_..._R1_H1_R1.H2).
tools/lint.py rejects that for this path (first line must be the FormalConjectures import, statement
must be type_of% @FlintCooksonHills.cookson_hills_series_converges). So the instruction to keep the
import line and statement EXACTLY could not be followed literally; I replaced both with the
lint-required ones. Backup of the inherited file: .oma/scratch/cookson_inherited_h2port_backup.lean.
Its lemma is kept (now OMA.CKselect).

## Approach
Inline the whole merged tree below R1 into one proofs file (generator: .oma/scratch/cookson_build.py,
output copy .oma/scratch/cookson_inlined.lean). Namespaces renamed: R1 -> OMA.CKa, R1.H1.R1 -> OMA.CKb,
R1.H1.R1.H3.R1 -> OMA.CKc. License headers stripped (they contain double quotes); short CREDIT header.

## What compiles (direct lake env lean from repo/.oma/formal-conjectures, 15 s, 1071 lines)
- OMA.CKa.* (R1 glue: pi exponent + dyadic -> Cookson summable), OMA.CKa.main
- OMA.CKb.main (params + select + exclusion -> pi exponent bound)
- OMA.CKc.main (H1 full rank + H2 rank loss -> exclusion)
- OMA.FCH.sep/blk/floor_close/floor_bound, OMA.CKdyadic (R1.H2)
- OAI.PiExponent.* parameter lemmas, OMA.CKparams (R1.H1.R1.H1)
- OMA.CKselect (R1.H1.R1.H2, the inherited lemma)
- OMA.solution : type_of% @FlintCooksonHills.cookson_hills_series_converges (from OMA.CKcore)

## Exact remaining gap (ONE sorry)
theorem OMA.CKcore : OMA.CKc.H1 ∧ OMA.CKc.H2
= the two determinant leaves of R1.H1.R1.H3.R1 (H1: truncated logarithmic interpolation matrix has
full row rank at cofinally many degree bounds; H2: rank loss at all large bounds when every selected
p_i/q_i is a q_i^(-nu) approximation of pi). This is the core of OpenAI family 017 (irrationality
exponent of pi is 2): /workspace/left-to-solve/ext/openai-math/lean/OAI/NumberTheory/PiExponent,
869 files, about 95k lines, toolchain v4.34.1.

## Dead ends
- Do not try to port PiExponent in a relay leg (recorded in memory twice).
- check.sh never compiles a file with sorry (lint stops first); compile directly instead.
- The lint forbids any second mention of the target name, even in comments (CREDIT header must not
  contain the dotted target name) and any double-quote character.

## Final state of this leg (02:56 CT)
- Official check: rejected | lint: forbidden: 'sorry' (only lint error; header and statement are now correct).
- Direct compile: 0 errors, 1 sorry warning (OMA.CKcore, line 1065).
- LESSON: oma_check.sh was routed to the remote PC and waited 878 s for pickup. Do NOT run it on a file
  that still has sorry. Use: python3 -I tools/lint.py FILE data/catalog.json (instant) plus
  cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean FILE (15 s).
- RESULT: STALLED. Blocker: OMA.CKcore = CKc.H1 and CKc.H2 (determinant leaves, OpenAI PiExponent core).
