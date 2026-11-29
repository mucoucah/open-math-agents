# Relay notes for Erdos835.johnson_chromaticNumber (prize: )


## Leg 2: codex  (12:13, 58 min, ended: exit)
File stats: proved lemmas 120, sorries 1, lines 5426 (was 1 / 1 / 15)
# Erdos835 Codex handover

## Verified parent partial

The import, OMA.solution statement and inherited `preleg_ported_OMA_solution_1` are preserved. `erdos835_small_or_nonprime` proves the bound for 3 ≤ k ≤ 9 and all composite k+1. It uses the credited trace and prime reductions and the existing `OMA.E835.noSmallColor10` exact-cover certificate at k=6. `erdos835_of_two_points` retains the two-point route. `cover_of_antipodal` and `antipodal_of_cover` give the odd-graph formulation. `pairedLinks_of_steiner` reduces k=10 to two S(3,4,14) systems sharing a point link and disjoint away from that point. `normalize_paired` and `checkSecondWords_true` reduce the shared link to two seed patterns using 544 kernel-checked relative matchings. All audited parent helpers use only propext, Classical.choice and Quot.sound.

## Exact open goals in the one placeholder

- `¬ OMA.Erdos835Enumeration.PinnedPaired OMA.Erdos835Enumeration.seed5` and the same with `seed32` for k=10.
- `¬ OMA.Erdos835Design.HasSteiner 17 5` for k=12.
- `∀ k ≥ 16, (k+1).Prime → ¬ OMA.Erdos835OddGraph.HasCover k`, where a cover uses every color exactly once in every closed neighborhood of the odd graph.

## k=10 scratch pipeline

Rust enumerated 200 and 240 STS leaves after the two seed patterns, each relabelable to one of the explicit Pasch-count 8 or 13 models in `erdos835_representatives.lean`. `erdos835_full_classification.lean` is the prospective Lean classifier, stopped after about 7.5 minutes without a final verdict. The separate seed5-only kernel check timed out at 205 seconds without a verdict. `complete_system`, the generic enumeration theorem, and the first proof shard compiled in isolation. `erdos835_assemble_shards.py` rebuilds the proof shards after glue edits.

For both representatives, exhaustive Rust search found 26 and 65 off-point SQS completions (lists `erdos835_sqs14_8.txt` and `erdos835_sqs14_13.txt`). `models8_checked` and `models13_checked` in `erdos835_overlap_models.lean` compiled with no axioms and establish that any two listed models share an off-point block. `exhaustive_of_check` and `exclude_paired_of_exhaustive` compiled in `erdos835_overlap_glue_test.lean`. They need kernel evidence of `checkOffPointCompleteness` for the two lists after the STS classifier.

## Dead ends and verification

Trace residues allow prime k+1. Contractions retain all k+1 colors. The first-shell starter condition with prime-cycle symmetry is feasible for p=13 and p=17. For fixed STS(13), uniform weights 1/6 solve the fractional off-point exact cover after one packing is forbidden, and mod-2 relaxations are also feasible. Matching propagation only cut the two SQS enumerations from 845205/855706 to 826407/836454 nodes. Direct SAT certificates were tens to hundreds of MB. Stronger paired-link exclusion at 15 points was unverified, so k=12 retains its S(4,5,17) gap.

Latest CI verdict rejects only the placeholder at lint. Force CHECK_REMOTE=local. The first prescribed checker invocation selected its configured remote route and reported pushing the baseline before I stopped it. Subsequent checks were local. The pinned direct Lean runner is `check_erdos835_local.sh`.

## Leg 3: fable  (13:35, 59 min, ended: exit)
File stats: proved lemmas 141, sorries 1, lines 6399 (was 120 / 1 / 5424)
# Erdos835 notes_fable (leg 3, 12:36 - 13:36)

## Honest status
Target = open Erdos problem 835 in full (all k>=3). Prime k+1>=17 is OPEN in the literature
(Ma-Tang only settle composite k+1). No acceptance possible without new mathematics.
This leg only shrank the k=10 part of the placeholder. RESULT will be STALLED.

## State of proofs/Erdos835.johnson_chromaticNumber.lean (installed 13:21, 363 KB, ONE sorry)
Built by scripts fable_integrate.py (stage 1), then stage 2/3 blocks, then candidate5
(.oma/scratch/fable_candidate5.lean). Backups: erdos835_before_fable_leg3.lean (codex state),
fable_candidate1.lean (stage 1, full compile clean 12:50), fable_stage3_backup.lean.
Full verification compile of the installed file started 13:21 (log /tmp/fable_c5.log);
see the last section of this file for its verdict. Evidence so far: stage 1 compiled clean in full;
stage 2/3 blocks produced no error in a full-context run before it was killed; tail compiled in the
scratch context fable_engine_light.lean.

New compiled declarations this leg (namespace OMA.Erdos835Enumeration unless noted):
stage 1 (codex scratch glue merged): completions, complete_system, rep8, rep13, representative,
  KnownRepresentative, WithKnownLink, withKnownLink_of_classified (new),
  Erdos835Overlap.check, overlap_of_check, models8, models8_checked, models13, models13_checked,
  ExhaustiveOffPointModels, checkOffPointCompleteness, exhaustive_of_check, exclude_paired_of_exhaustive.
stage 2/3 (new, fast kernel classifier for STS(13) through a seed):
  Pins.cons, branch_cases, contained_eq_land, land_pred_of_short, firstOpen, firstOpen_some,
  firstOpen_none, fastExt, ext_sub_fast, system_eq_of_covered, LeafCert, leafKey, leafOK,
  known_of_leafOK, bestPoint, pairAt, classify, classify_sound.
tail: pairsLit, cert5 (200 rows), cert32 (240 rows), pairsLit_eq, pairsLit_mem,
  classifySeed5, classifySeed32 (each takes the Boolean evaluation as hypothesis).

## Exact remaining gap (one sorry hremaining in OMA.solution, six conjuncts)
(a') classify cert5 pairsLit 20 seed5 = true      closed Boolean; kernel evaluates it (see below)
(b') classify cert32 pairsLit 20 seed32 = true    closed Boolean; kernel evaluates it (see below)
(c) checkOffPointCompleteness 0 models8 = true    (26 SQS(14) completions of rep8; true by Rust + Python)
(d) checkOffPointCompleteness 1 models13 = true   (65 completions of rep13; true by Rust + Python)
(e) not HasSteiner 17 5   (k=12; Ostergard-Pottonen 2008, huge computation)
(f) forall k>=16, (k+1).Prime -> not HasCover k   (OPEN PROBLEM, the real blocker)

## About (a'),(b')
classify = DFS over all triple systems through the seed using only land/sub/testBit; the branching
pair is a heuristic (max degree point) that is RECHECKED, so soundness (classify_sound) does not
depend on it; leaves are looked up in the certificate by key (sum 3^b) mod (2^61-1), giving the model
index and a relabeling word. Generator: fable_gen_cert.py (Python DFS + isomorphism search; all
440 leaves verified in Python; keys distinct).
decide +kernel on (a') alone in the light scratch file ran 80 s through most leaves before an
(old, since fixed) key collision, so about 2-3 min each. Putting both checks into the big file made
Lean reach 12 GB and thrash (killed at 13:20). To close (a'),(b'): split each check into
sub-theorems per first/second level branch (branch_cases + classify_sound on each child) so every
kernel call is small, or run on a machine with more memory. 2857 nodes per seed.

## Independent validation (Python, no Lean)
- fable_count_sqs.py: exactly 26 completions for rep8 and 65 for rep13 (matches codex Rust).
  Node counts: lex static order 17.0M, max-degree-pair heuristic 5.0M, full MRV 826K (codex DLX),
  colex far worse.
- models8/models13: every model is a valid SQS(14) with the right link, sorted, distinct,
  witnesses pairwise meet.

## Feasibility of (c),(d) in kernel (for the next leg)
Kernel speed measured: about 28 ms per node for a list based engine. Even a bitmask engine near
1 ms per node needs about 14 min per model at 826K nodes, beyond the 20 min CI limit. A feasible plan
needs orbit reduction by the automorphism group of the link (order 6 for rep8, 39 for rep13) or a
structurally smaller certificate. Do not retry plain decide +kernel on checkOffPointCompleteness.

## Dead ends (do not repeat)
- decide +kernel on the list/bitIndices based enumerators (codex: 205 s and 7.5 min, no verdict).
- No LP / parity / trace certificate for k=10 (codex).
- Restriction of harmonic functions (top Johnson eigenspace) to one Steiner system is NOT injective
  (antipodal symmetry kills half), so no rank argument against three disjoint systems.
- Leaf keys by sum of b, b^2 (constant on all STS(13)) or b^3 (collisions): use the modular hash.
- Both classify checks inside the big file in one go: 12 GB, thrash.
- oma_check.sh routes to remote PC (CHECK_REMOTE file = pc); for sorry files use
  bash .oma/scratch/check_erdos835_local.sh FILE (direct lean, 3.5 min for the file, 10 GB peak)
  and python3 -I tools/lint.py FILE data/catalog.json.

## Verification verdict (13:35): CLEAN
Full direct compile of the installed proofs/Erdos835.johnson_chromaticNumber.lean finished at 13:35:
0 errors, only the single sorry warning at OMA.solution (log /tmp/fable_c5.log; wall 13 min because the
machine stalled under other sessions, CPU 7 min). Lint: only forbidden sorry. 6399 lines, 363 KB.
