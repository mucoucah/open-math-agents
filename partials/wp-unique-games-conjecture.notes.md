# Relay notes for wp-unique-games-conjecture (prize: )


## Leg 2: fable  (02:03, 31 min, ended: no_progress_10m)
File stats: proved lemmas 84, sorries 0, lines 2209 (was 84 / 0 / 2209)
(the model wrote no notes; see partial_fable.lean)

## Leg 2: fable  (15:28, 59 min, ended: exit)
File stats: proved lemmas 509, sorries 1, lines 12992 (was 84 / 1 / 2211)
# notes_fable.md  wp-unique-games-conjecture  (leg 2b, fable manager, started 14:28 CT 1 Dec)

## PLAN (decomposition; all sub-goals are lemmas in proofs/wp-unique-games-conjecture.lean)
Target = Khot UGC as stated (GapNPHard). Merged upstream chain (all by @my-other-github-account / Banana Bae,
R1 by MHadi Jannatabaadi PR 13145), ported from openai/math 3344da5 (Apache-2.0):
  S.main  <= R1.H1 (Cook-Levin to 3-colouring, PROVED upstream, 233 KB) + R1.H2
  R1.H2   <= A := R1.H2.R1.H1 (binary 3SAT -> gap UG)  + R1.H2.R1.H2 (3-col -> 3SAT, PROVED, already in file)
  A       <= L1 := R1.H2.R1.H1.R1.H1 (3SAT -> ternary parity tables, gap 1-xi vs 4/5; = PCP + Hastad)   OPEN
           + B := R1.H2.R1.H1.R1.H2
  B       <= L2a := ...H2.R1.H1 (parity tables -> translation UG matrix games, 1-d vs 99/100; core UG thm) OPEN
           + L2b := ...H2.R1.H2 (translation UG 1-d vs 99/100 -> simple UG 1-delta vs eps; repetition)     OPEN
Step 1 (me, script): inline the 4 merged reductions + the Cook-Levin leaf; OMA.solution := chain applied to
  three named sorry lemmas leaf_L1, leaf_L2a, leaf_L2b. Everything else sorry-free.
Step 2 (provers): attack sub-goals of the leaves, smallest first (L2b pieces from open PR 131219 by pmcao).

## STATUS
(see bottom; updated every few minutes)

### 14:36 STEP 1 DONE (compiles, 0 errors, 90 s direct compile, 386 KiB, 7015 lines)
proofs/wp-unique-games-conjecture.lean now = 4 merged reductions (namespaces OMA.R_wp_unique_games_conjecture_R1...)
 + Cook-Levin leaf inside namespace OMAProof.Leaf_R1_H1 (leaf_main) + inherited 3-col->3SAT leaf at root
 (preleg_ported_OMA_solution_1) + namespace UGLeaves: leaf_L1, leaf_L2a, leaf_L2b (the ONLY 3 sorries),
 step_B, step_A, step_R1_H2, step_R1_H1, and OMA.solution := R1.main step_R1_H1 step_R1_H2 (sorry-free glue).
Rebuild: python3 .oma/scratch/ugc/build.py OUT  (sources: reductions/, proofs/...R1.H1.lean,
 .oma/scratch/ugc/inherited_start.lean, .oma/scratch/ugc/leaves.lean).
Direct compile: FC=/workspace/left-to-solve/repo/.oma/formal-conjectures;
 elan run $(cat $FC/lean-toolchain) lake -d $FC env lean ABS_PATH   (OMAStatements olean exists locally).
Lint: only complaint is the 3 sorries.

### 14:46 STEP 2a DONE in scratch (v2 = .oma/scratch/ugc/assembled_v2.lean, 0 errors, 94 s, 605 KiB, 12888 lines)
- Ported OpenAI repetition closure: 28 modules (Foundations, Games, Repetition) compile UNCHANGED in our Mathlib
  (raw concat 490 KB, 23 s). Pruned to the cone of the bridge: 176 KiB (.oma/scratch/ugc/rep/pruned.lean, 8 s).
  Scripts: rep/gen.py (closure -> src/), rep/assemble.py, rep/probe_tail.lean (dep graph dump), rep/prune_ug.py.
- Bridge PROVED by prover: UGBridgeDS.ds_H1 : DS_H1 = raw Dinur-Steurer bound = H1 of open PR 131219 (pmcao)
  (rep/ol/bridge.lean; rep/ol/UGRep.olean is a scratch olean for fast iteration, chk.sh there).
- v2 file: + pmcao reduction (namespace OMA.R_..._R1_H2_R1_H1_R1_H2_R1_H2_R1, Helpers, H1, H2, main) + namespace
  OMAProof.DS (pruned port + bridge) + UGLeaves.leaf_DS (PROVED), leaf_amp (sorry), leaf_L2b := pmcao main.
  Sorries: leaf_L1, leaf_L2a, leaf_amp. Build: python3 .oma/scratch/ugc/build_v2.py OUT.
- Size note: v2 is over the 512 KiB lint cap (the complete proof cannot fit the cap anyway, see below).

### NEXT (in progress): single-gap route
step_A (3SAT -> gap UG, = R1.H2.R1.H1) follows from the STATEMENT of OpenAI theorem11 (comparator challenge;
its definitions are already in the file, namespace OAI.UniqueGamesTheorem...) by a small bridge
(UGBridge11.stepA_of_theorem11, scratch .oma/scratch/ugc/b11/bridge11.lean, base olean b11/UGBase.olean,
check b11/chk.sh bridge11.lean). Then OMA.solution has ONE sorry = OAITheorem11 (pure port of openai/math
lean/OAI/Computability/UniqueGames, 478 modules, 8.7 MB: cannot fit 512 KiB nor the 4096 KiB whitelist max).

### 14:53 STEP 2b DONE in scratch: v3 = .oma/scratch/ugc/assembled_v3.lean (0 errors, 94 s, 609 KiB, 12982 lines, ONE sorry)
- UGBridge11 (prover, verified): permOf, toEdge, nodup_of_inj, conv, encodeWords_eq, tableWords_eq, bits_conv,
  count_eq, fraction_conv, stepA_of_theorem11 : OAITheorem11 -> R1.H2.R1.H1  (scratch b11/bridge11.lean).
- The only sorry is UGLeaves.oai_theorem11 : UGBridge11.OAITheorem11 = verbatim statement of
  OAI.UniqueGamesTheorem.theorem11 (comparator challenge of openai/math, Model.lean defs identical to the
  section of the inherited leaf marked OAI.Computability.UniqueGames.Model).
- Leaf route kept sorry-free: leaf_DS (proved), leaf_L2b_of_amp, step_A_of_leaves (open leaves as hypotheses).
- Build: python3 .oma/scratch/ugc/build_v3.py OUT ; install = cp to proofs/ (scheduled right after 14:58).

### 14:54 STEP 3 RUNNING: full port of theorem11 (closure of lean/OAI/Computability/UniqueGames/Main.lean)
- .oma/scratch/ugc/full/: gen.py -> src/ (478 modules, 8500 KiB), full_raw.lean (8.6 MB, 185959 lines),
  probe.lean = raw concat + dependency-graph dump (graph.txt), compiling since 14:54 (log full/probe.log).
  After 2 min: RSS 6.8 GB (box has 15 GB): watch for OOM.
- Lint tokens to fix in the port if it is ever to be accepted: identifiers initialize (134), prefix (9),
  opaque (3), attribute (87), notation (1), @[instance_reducible] (12), @[ext] (1). Size cap: 512 KiB, whitelist
  max 4096 KiB (tools/lint.py), so a single-file complete proof (about 9 MB) cannot be accepted as is.
- v4 plan (build_v4.py, to write): header + reductions R1, R1.H2.R1 + Cook-Levin leaf (wrapped, BEFORE the
  port so that its open OAI... lines stay unambiguous) + port at root + inherited leaf MINUS its section
  OAI.Computability.UniqueGames.Model (identical to the port's Model.lean) + UGBridge11 + glue
  oai_theorem11 := fun e d a b c f => OAI.UniqueGamesTheorem.theorem11 e d a b c f.
  Known clash risk: port declares OAI.UniqueGamesTheorem.BinaryEncoding.frame; leaf has UGBridge.SAT.frame.

### 15:01 INSTALLED: proofs/wp-unique-games-conjecture.lean = v3 (compiled, ONE sorry = UGLeaves.oai_theorem11)
 + corollary UGLeaves.step_R1_H2_of_theorem11 (one line, same term shape as the compiled step_R1_H2;
   NOT yet compiled because the full-port probe occupies the single Lean slot; verify at the next free slot:
   bash .oma/scratch/ryser/chk.sh ABS/proofs/wp-unique-games-conjecture.lean, about 95 s).
 Compiled fallback without the corollary: .oma/scratch/ugc/assembled_v3.lean.
 Next small step (scratch assembled_v3b.lean): + UGLeaves.main_of_theorem11 (theorem11 statement => site statement).
### Full-port probe (started 14:54:20, timeout 25 min): log .oma/scratch/ugc/full/probe.log, graph full/graph.txt.
 Rate about 19 min per whole-file compile. First errors (single-file drift, all small):
  - Games.RoundingLemmas (probe line 8547): rw [cast_sum, cast_sum] at hr fails after push_cast (cast shape).
  - PCP.SourceNoiseParameterLemmas (16468): apply sum_congr rfl fails.
  - Gadgets.AdaptivePathsLemmas (25572..26429): harmonic ambiguous (_root_.harmonic from import Mathlib versus
    opened Harmonic.harmonic): qualify the name.

### 15:05 v3b VERIFIED (scratch assembled_v3b.lean: 0 errors, 101 s, ONE sorry at UGLeaves.oai_theorem11)
 = v3 + UGLeaves.step_R1_H2_of_theorem11 + UGLeaves.main_of_theorem11 (OAITheorem11 -> site statement, no sorry).
 The installed file (v3 + first corollary) is a sub-text of v3b, so it is verified as well.

### 15:03 Full-port probe STOPPED by me (my own process): 9 GB RSS at 43% (line 80.8k of 186k) after 8 min, box
 (16 GB, shared with the wt11 leg) went into swap. Partial log: full/probe_partial_killed_1503.log (149 errors,
 6 root causes in the first 43%):
  1. Games.RoundingLemmas +579: push_cast then rw [cast_sum, cast_sum] at hr fails (cast shape drift).
  2. PCP.SourceNoiseParameterLemmas +731: apply Finset.sum_congr rfl after convert/congr 1 fails.
  3. Gadgets.* (HarmonicLoss, AdaptivePathsLemmas, QuotientLemmas, ConcatenationLemmas, BlockDescentLemmas,
     BaseConstruction): harmonic / harmonic_succ ... ambiguous with Mathlib root harmonic under import Mathlib.
     Pre-fix applied in full/mod/prep_mod.py: rename harmonic* -> harmonicQ* in all modules.
  4. Gadgets.NonlinearRecurrenceLemmas +485 (cannot omit referenced section variable) and +608 (isDefEq
     timeout 200000): probably cascades of 3, recheck.
  5. Gadgets.ActualGadgetLemmas +281: unknown constant (cascade).
  6. Analysis.MatrixNoiseLemmas: local notation G broken by my quote replacement; lint forbids notation anyway.
     Pre-fix in prep_mod.py: notation line removed, token G expanded to (E →ₗ[F2] F) (70 uses).
 Shims needed (name drift): OAI.ite_eq_left/right, OAI.dite_eq_left/right, Finset.prod_le_prod₀
 (.oma/scratch/ryser/shims.lean), e.g. Foundations.FiniteTrialsLemmas uses ite_eq_right.

### 15:07 Per-module port checker RUNNING (resumable, one Lean at a time, hard stop 15:26)
 full/mod/prep_mod.py  -> msrc/OAI/...lean (import Mathlib + import OAIShims + OAI imports + pre-fixes)
 full/mod/modcheck.sh HHMM -> ol/OAI/...olean per module, status.txt (OK|ERR|TIMEOUT|SKIPDEP), logs/ for failures.
 A module with errors writes no olean, so its dependents show SKIPDEP: fix the ERR frontier in prep_mod.py
 (or msrc), rerun modcheck.sh; OK modules are skipped. About 5 s per module, 478 modules.
 Whole-file assembly afterwards: build_v4b.py OUT PORTFILE (port at root AFTER the wrapped Cook-Levin leaf,
 inherited leaf minus its Model section, glue leaves_v4b.lean with oai_theorem11 := OAI...theorem11). NOT RUN.
 The whole-file compile needs a machine with more than 16 GB RAM (or the PC checker).

## FINAL SUMMARY (written 15:16; leg hard max about 15:28)
APPROACH: assemble OMA.solution from the merged chain; replace the three open upstream leaves by ONE external
 statement (OpenAI theorem11) through a proved bridge; port the OpenAI proof for the rest.
INSTALLED FILE (verified 15:05, direct compile 101 s, 0 errors): proofs/wp-unique-games-conjecture.lean
 = .oma/scratch/ugc/assembled_v3b.lean, 610 KiB, 12992 lines, exactly ONE sorry.
 Compiled pieces: reductions R1, R1.H2.R1, R1.H2.R1.H1.R1, R1.H2.R1.H1.R1.H2.R1 (merged) and the split of
 open PR 131219; OMAProof.Leaf_R1_H1.leaf_main (Cook-Levin, merged leaf); preleg_ported_OMA_solution_1
 (3-col -> 3SAT, merged leaf); OMAProof.DS.* + OMAProof.DS.UGBridgeDS.ds_H1 (Dinur-Steurer bound, port);
 UGBridge11.{permOf,toEdge,nodup_of_inj,conv,encodeWords_eq,tableWords_eq,bits_conv,count_eq,fraction_conv,
 stepA_of_theorem11}; UGLeaves.{step_A,step_R1_H2,step_R1_H1,step_R1_H2_of_theorem11,main_of_theorem11,
 leaf_DS,leaf_L2b_of_amp,step_A_of_leaves}; OMA.solution := R1.main step_R1_H1 step_R1_H2.
EXACT REMAINING GAP: UGLeaves.oai_theorem11 : UGBridge11.OAITheorem11
 = forall eps delta in (0,1/2), Nonempty (OAI.UniqueGamesTheorem.Explicit.MachineOutputContract.BinaryGapReduction
 eps delta), i.e. the statement of OAI.UniqueGamesTheorem.theorem11 (openai/math 3344da5,
 lean/ComparatorChallenges/UniqueGamesTheorem.lean; proof = closure of lean/OAI/Computability/UniqueGames/Main.lean,
 478 modules, 8500 KiB).
BLOCKERS (structural, not mathematical):
 1. Size: lint cap 512 KiB, whitelist max 4096 KiB (tools/lint.py); the file is already 610 KiB and the port adds
    about 8.5 MB (unpruned). check.sh also has a 30 min compile limit.
 2. Machine: one whole-file compile of the raw port reached 9 GB RSS at 43% after 8 min on the shared 16 GB box.
 3. Port drift: small single-file errors, being cleared module by module (full/mod/, FIXES.md, status.txt).
DEAD ENDS / DO NOT REPEAT:
 - Do not launch the 8.6 MB whole-file compile on this box (swap). Use full/mod/modcheck.sh (per module).
 - Replacing double quotes by single quotes breaks `local notation` (one use, Analysis.MatrixNoiseLemmas): expand it.
 - Wrap ports in their own namespace and place them BEFORE any root-level namespace of the same name
   (open X opens every matching namespace, which makes names ambiguous).
 - The upstream leaves L1 (3SAT -> parity tables), L2a (matrix gap), amplification H2 are each MB-scale ports;
   none is provable from scratch in a leg. Only the Dinur-Steurer hypothesis of PR 131219 was cheap (176 KiB).
NEXT STEPS for a later leg: (a) rerun full/mod/modcheck.sh until status.txt has no ERR/SKIPDEP (fix frontier
 errors in msrc + fixed/, log them in FIXES.md); (b) concatenate the fixed modules (full/assemble.py reads src/,
 switch it to mod/msrc bodies without their import lines), prune with the probe (rep/probe_tail.lean,
 full/prune_ug.py, keep.txt), (c) python3 build_v4b.py OUT PORT and compile on a machine with more RAM;
 (d) the result cannot pass lint (size): report the cap, or cut the port into upstream step proofs instead.

### 15:23 Port drift fixes so far (all verified per module, listed in .oma/scratch/ugc/full/mod/FIXES.md,
 fixed sources in full/mod/fixed/, prep_mod.py uses them verbatim):
 Games.RoundingLemmas (try rw after push_cast), PCP.SourceNoiseParameterLemmas (le_trans (le_of_eq _) h instead of
 convert), Gadgets.NonlinearRecurrenceLemmas (prover: omit list keeps [Fintype B]; three convert ... using 4 for a
 DecidableEq (Copies B K) instance mismatch; no heartbeat increase needed), harmonic -> harmonicQ rename (works),
 notation G expanded in Analysis.MatrixNoiseLemmas (not reached yet by the module pass).
 Single-module check: full/mod/modone.sh OAI/Computability/UniqueGames/<Dir>/<Module>  (about 20 s).
 Module pass restarted 15:23 with hard stop 15:26; see full/mod/status.txt for the frontier (OK count, ERR lines).

### 15:27 END OF LEG. Module pass stopped: 92 of 478 modules OK, frontier errors: none. No Lean process of this leg left running.
 Installed proof file unchanged since 15:10 (v3b, verified, ONE sorry = UGLeaves.oai_theorem11).
 RESULT: STALLED (blocker: the remaining statement is the OpenAI theorem11 port, 8.5 MB, over the 512 KiB cap and
 over the 4096 KiB whitelist max; whole-file compile does not fit the 16 GB box).

### 15:28 Resumed after the keep-working note (3 minutes): module pass continued, now 108 of 478 modules OK;
 frontier errors: none. No Lean process of this leg left running. Proof file unchanged (v3b, verified,
 ONE sorry = UGLeaves.oai_theorem11). The sorry cannot be closed without the 8.5 MB port (see FINAL SUMMARY).
 To continue: cd .oma/scratch/ugc/full/mod && ./modcheck.sh HHMM (resumable), fix ERR modules with modone.sh.
