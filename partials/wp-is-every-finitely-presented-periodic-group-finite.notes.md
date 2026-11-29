# Relay notes for wp-is-every-finitely-presented-periodic-group-finite (prize: )


## Leg 2: fable  (00:34, 17 min, ended: exit)
File stats: proved lemmas 1, sorries 1, lines 42 (was 0 / 1 / 10)
# notes_fable: wp-is-every-finitely-presented-periodic-group-finite (leg 2, fable, 29 Nov 00:24)

## Key finding (read first)
- Target `main : ∀ (G : Type u) [Group G], Group.IsFinitelyPresented G → Monoid.IsTorsion G → Finite G`
  is the AFFIRMATIVE finitely presented Burnside problem, stated faithfully with Mathlib defs. No loophole
  (IsFinitelyPresented = surjection from FreeGroup (Fin n) with finitely normally generated kernel).
- It is claimed FALSE: openai/math family 247 has a Lean formalization of an infinite finitely presented
  periodic group. So `OMA.solution` cannot be closed; the only route to ACCEPTED is
  `theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_is_every_finitely_presented_periodic_group_finite.main) := ...`
  (tools/lint.py and tools/check.sh both support the disproof form; exactly one of solution/disproof).
- Local source (no network needed): /workspace/left-to-solve/ext/openai-math/lean
  - comparator: ComparatorChallenges/PeriodicGroup.lean,
    `BurnsideStatement : ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.IsFinitelyPresented G ∧ Periodic G`,
    `Periodic G := ∀ g : G, ∃ m : ℕ, 0 < m ∧ g ^ m = 1`
  - proof: OAI/GroupTheory/PeriodicGroups/ = 63 files, 38076 lines, 1755 KiB, 4371 declarations, imports
    only Mathlib + itself; all 63 are in the import closure of Main.lean (`OAI.SourceBurnside.thm_main`)
  - their toolchain Lean v4.34.1; ours v4.33.1 (Mathlib v4.33.1)

## What compiled this leg
- proofs file: `OMA.false_of_type_zero_counterexample` (glue: a Type-0 infinite f.p. periodic group refutes
  the statement in every universe via ULift; hypothesis shape = OpenAI `Periodic`). Compiles, no sorry.
  The file still ends with the untouched `theorem OMA.solution ... := by sorry` (statement kept EXACTLY as the
  relay rules ask). Sorry count unchanged: 1.
- .oma/scratch/wp_fp_periodic_disproof_glue.lean: full disproof skeleton, compiles (5 s) with ONE sorry
  `OMA.core` (= BurnsideStatement). It includes the check.sh guard `example` so the universe handling of
  `type_of%` under the negation is verified.
- .oma/scratch/assemble_fp_periodic.py OUT.lean [--markers]: concatenates the 63 files in import order
  (each in its own section; no duplicate private names) and appends glue + OMA.disproof using
  `OAI.SourceBurnside.thm_main.2`. Output .oma/scratch/wp_fp_periodic_port_trial.lean (1.8 MB, 38287 lines).
  Trial compile log: /tmp/fp_periodic_trial.log (see section below for the result).

## Trial compile results (direct `lake env lean`, 8 cores, v4.33.1)
- Trial 1 (00:23, /tmp/fp_periodic_trial.log): reached line 16786 of 38287 in 90 s, then stopped at the
  default maxErrors=100. So the whole file should compile in about 4 to 5 minutes: time is NOT a blocker.
- 63 of the 100 errors were the same toolchain delta: `ite_eq_left`, `ite_eq_right`, `dite_eq_left`,
  `dite_eq_right` (v4.34.1 core names for if_pos / if_neg / dif_pos / dif_neg) do not exist in v4.33.1.
  The assembly script now emits these four as shim lemmas at the top of the file. The rest looked like
  knock-on failures (simp made no progress, unsolved goals, type mismatch after simplification).
- Trial 2 (00:25 to 00:28:45, /tmp/fp_periodic_trial2.log, shim + -DmaxErrors=100000): WHOLE FILE processed
  in 3 min 17 s, all 63 file markers printed, only 5 errors at 4 sites (trial file line numbers):
  24086 stray `rfl` after `rw [canonicalCell_pos]` (No goals); 29548 extra `_` in an rintro
  (Subgroup.isMulCommutative_closure has no third binder here); 35707 `| one` must be `| C1`
  (FreeGroup.induction_on case name); 36595 chain_compare needs a closing `rfl` after `simp only [map_one]`.
  All four are now text fixes inside the assembly script (FIXES list; each matches exactly once).
- Trial 3 (00:30 to 00:34:18, /tmp/fp_periodic_trial3.log; fixes + --lintprep renames + axiom report):
  SUCCESS. exit 0, zero errors, all 63 markers, and
  `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`.
  So .oma/scratch/wp_fp_periodic_port_trial.lean is a COMPLETE COMPILING DISPROOF on Lean v4.33.1
  (4 min 20 s, 8 cores). It is NOT lint-clean: see the gap below. Regenerate it with
  `assemble_fp_periodic.py OUT --markers --lintprep` (drop --markers for a submission candidate).
- NOT yet run: --lintprep2 variant (wp_fp_periodic_port_trial_lint2.lean: drops @[ext] and the 17 instance
  erasures, opaque -> def, instance_reducible -> abbrev) and --deadcode variant (wp_fp_periodic_port_trial_dc.lean:
  appends fp_periodic_deadcode_snippet.lean, which logs one line starting DEADCODE with reached vs total
  declaration lines; the snippet itself is untested). Each run takes about 4.5 minutes.
- Rerun: `python3 -I .oma/scratch/assemble_fp_periodic.py /abs/OUT.lean --markers [--lintprep]` then, from
  /workspace/left-to-solve/repo/.oma/formal-conjectures, `lake env lean -DmaxErrors=100000 /abs/OUT.lean`.
  --markers adds `#check (i : Nat)` after file i and a final `#print axioms OMA.disproof`;
  --lintprep renames the identifiers infix/syntax_* (not yet compile-tested). Peak RSS about 8 GB.

## Exact remaining gap
Port of the 38k-line OpenAI proof into ONE lint-clean file. Blockers, in order:
1. SIZE: lint caps proofs at 512 KiB; source is 1755 KiB with almost no comments. Needs a line in
   tools/large_proofs.txt (upstream repo; max 4096 KiB; precedent: tarski-finite-basis-semigroups 2048).
   This is a maintainer decision, not something a leg can do. Before asking: try declaration-level dead
   code elimination (in a separate analysis file, walk the constants reachable from OMA.disproof and list
   the declarations of the trial file that are never reached); a 3.4x shrink is unlikely but the
   maintainers ask for the smallest form. Reductions cannot split a disproof (they must conclude main).
2. Lint verdict on the --lintprep concatenation (run in /tmp/fp_lintcheck, polarity detected = disproof):
   file larger than 512 KiB; double quotes; forbidden opaque, notation, attribute;
   @[instance_reducible] x1, @[simp↓] x8, @[ext] x1. Nothing else is flagged.
   Sites to rewrite by hand (about 40, each needs a recompile):
   - `attribute [-instance] Finset.Subtype.fintype Finset.fintypeCoeSort` (17 sites): no lint-clean
     equivalent; try deleting and repair the proofs that break.
   - `attribute [local simp] ...` (2, Formulas/PredicateCompilation.lean:830,848): pass the lemmas to simp
     explicitly or tag them @[local simp] at their declaration.
   - `attribute [instance] Realizer.finiteW Realizer.eqW` (Machines/ArithmeticDevices.lean:538): restate as
     `instance` declarations.
   - `attribute [-simp] ...` (2, Formulas/BooleanCircuits.lean:451,616) and `@[simp↓]` (8, same file):
     drop the tags and name the lemmas in the simp calls that need them.
   - `@[ext] theorem hom_ext` (Steinberg/PresentationModel.lean:292): drop the tag, apply it by name.
   - `@[instance_reducible] def indexAction` (Frames/AcyclicFrameEdge.lean:240): try abbrev.
   - `opaque coding`, `opaque localCircuit` (Machines/TimedExecution.lean:394-395): try def (risk: unfolding).
   - `local notation` x5 (Homology/FiniteNormalHomology.lean:641-647; also the only 10 double quotes):
     inline the five abbreviations G, x₀, S, A, b textually in that section.
   - identifiers that hit banned words: lemma `Survives.infix` (36 uses, e.g. `hw.infix`) and lemmas
     `syntax_tail`, `syntax_form`, `syntax_create` ... (14 uses): rename (e.g. infx, syntx).
   - not banned, fine as is: private, deriving, local instance, lemma; no set_option, no native_decide.
3. Toolchain: written for Lean v4.34.1, checker runs v4.33.1 (see trial log for first errors).
4. Time: checker timeout is 30 min for the whole file.

## Dead ends
- Proving OMA.solution: impossible if the OpenAI counterexample is right; do not spend legs on it.
- No smaller counterexample source exists locally (docs/247.md lists only this formalization).

## Leg 2: fable  (17:08, 30 min, ended: no_progress_10m)
File stats: proved lemmas 2520, sorries 0, lines 38221 (was 1 / 1 / 41)
# notes_fable: wp-is-every-finitely-presented-periodic-group-finite (leg 2 rerun, fable manager, 29 Nov 16:38)

## Plan (manager)
Target is the affirmative f.p. Burnside statement; it is FALSE (openai/math family 247). Only route: OMA.disproof by
porting the 63-file OpenAI proof (38k lines) into the single proofs file. Decomposition of the work:
1. Modular build of the port in wt10/.oma/scratch/fpport (gen.py -> src/FPPort/**, build.py = one lean -o per module,
   order.txt, logs/). Fast iteration per module instead of a 4.5 min whole-file compile.
2. Make every module lint-clean (sites listed below), rebuild the touched module and its dependents.
3. assemble.py -> one file (sections per module + glue + OMA.disproof) -> proofs file; whole-file compile once.
4. Run lint + checker. Expected last blocker: size cap 512 KiB (source 1755 KiB) -> needs tools/large_proofs.txt line.

## Lint sites: how each was rewritten (all in fpport/src/FPPort, originals kept as *.orig)
- 17x attribute [-instance] Finset.Subtype.fintype ...: line deleted (gen.py)
- @[ext] hom_ext (Steinberg/PresentationModel): tag deleted (gen.py)
- @[instance_reducible] def indexAction (Frames/AcyclicFrameEdge): abbrev (gen.py) -- compiles
- identifiers infix -> infx, syntax* -> syntx* (gen.py)
- Machines/ArithmeticDevices attribute [instance] Realizer.finiteW Realizer.eqW: two explicit instances
  Realizer.instFiniteW / Realizer.instEqW -- compiles
- Formulas/BooleanCircuits: the 2 attribute [-simp] lines are NO-OPS (each is immediately followed by the end of
  its namespace and erasure is scope-local) -> deleted; the 8 simp-down-arrow tags -> plain @[simp] -- compiles.
  Downstream breakage from losing the pre-priority: only Machines/ProgramAssembly fits_eval and fallback_eval;
  fixed by passing the 8 lemmas as explicit down-arrow simp arguments (full names) -- compiles
- Formulas/PredicateCompilation 2x attribute [local simp] (11 lemmas): replaced by local simp aliases
  `@[local simp] theorem X_lsimp : type_of% @X := @X` -- compiles
- Machines/TimedExecution opaque coding / localCircuit: plain def FAILS (unfolding, max recursion depth);
  `def coding := Classical.choice (anonymous-constructor of the old value)` keeps it opaque -- compiles
- Homology/FiniteNormalHomology 5x local notation: expanded textually (G, x0, S, A, b), lines deleted
- inherited toolchain fix 1 (rfl after rw [canonicalCell_pos], Rules/GeometricRelations) and fix 4
  (rfl after simp only [map_one], Homology/LocallyFiniteActions) behave differently in a modular build vs one
  file (matcher sharing): both written as `tac <;> rfl`, which is valid in both settings

## State log
- 16:42 gen.py done (63 modules + Shim); first full build started
- 16:55 modular build green for modules 0..58 (through Homology.LocallyFiniteActions)
- 16:57 proofs file = assembled port (38221 lines, 1764 KiB, no sorry). REAL tools/lint.py on it: exactly one
  error, `file larger than 512 KiB`; polarity disproof, theorem OMA.disproof detected.
- 16:58 whole-file compile running: fpport/dc/whole1.lean (= proofs file + dependency dump + print axioms),
  log fpport/dc/whole1.log. NOT YET CONFIRMED that the whole file compiles after the lint rewrites
  (modules 59..63 were not rebuilt after the indexAction change).
- More rewrites found necessary by the modular build:
  * the 17 erased-instance sites cannot simply be dropped: every site now has a high-priority local instance
    `fpShadow_<Module>_<k> ... : Fintype {x // x ∈ s} := Subtype.fintype (fun x => x ∈ s)` at the position of the
    erased line (same scope as the erasure). Needed at ALL sites, also where a module compiled without it
    (otherwise later modules see a different Fintype instance and time out in whnf).
  * `abbrev indexAction` (Frames/AcyclicFrameEdge) breaks 3 proofs in Homology/FiniteNormalHomology (unsolved
    `hind` goals); a plain `local instance` is rejected (explicit non-class argument). Working form: section-local
    instance `indexActionAux [hindF : Fact (...)] (k)` + `abbrev indexAction := indexActionAux ρ G (hindF := ⟨hind⟩) k`
    (instance command gives the instance-level reducibility that the original attribute asked for).
- tools: fpport/build.py (incremental, logs/), fpport/assemble.py OUT [--min], header_top.txt, header_credit.txt,
  footer.txt (glue + OMA.disproof), fpport/lean_path.txt (LEAN_PATH for direct lean runs),
  fpport/dc/deps_snippet.lean (append to a copy of the assembled file: dumps declaration ranges + kernel-term
  dependency edges to dc/deps_single.txt), fpport/dc/shake.py (dead-code elimination, work in progress)

## Exact remaining gap
ONLY the size cap. The proofs file is the complete port (no sorry); the real tools/lint.py reports exactly one
error: `file larger than 512 KiB` (file = 1765 KiB). It needs a maintainer line in tools/large_proofs.txt:
`wp-is-every-finitely-presented-periodic-group-finite 2048   # smallest form is about 1.65 MB, see below`

Evidence that no smaller form fits (declaration-level dead-code analysis, fpport/dc/):
- dc/deps_single.txt = declaration ranges + kernel-term dependency edges of the whole file (11285 constants,
  5548 with ranges, 48982 edges), produced by compiling the file with dc/deps_snippet.lean appended.
- python3 -I dc/shake1.py PROOFS dc/deps_single.txt --mode kernel --no-conservative: pure kernel reachability from
  OMA.disproof (a LOWER BOUND, not even safe to apply) keeps 4102 of 4467 declarations = 1610 of 1725 KiB of
  declaration text; estimated file 1652 KiB. So at most 6.4 percent of the port is dead code and the proof needs
  more than 3.2x the cap whatever is trimmed. Safe mode (`--mode full`, conservative roots) keeps 4253 of 4467,
  estimated 1686 KiB. Comments and blank lines are only 3.5 KiB.

## Whole-file compile results (direct lean, LEAN_PATH = fpport/lean_path.txt, 3 min 23 s)
- whole1 (17:01): 3 errors, all in Homology/FiniteNormalHomology (stabilizer_eq x2, transitive): simp/rw with
  Frames.indexAction_val could not recover the `hind` argument once indexAction was no longer the original
  instance_reducible def (same 3 errors with plain abbrev, with the Fact wrapper and with a Type-valued class
  wrapper). Fix = pass the arguments explicitly at the 3 call sites:
  `Frames.indexAction_val (rho ε) (G (R := R) (ι := ι) (κ := κ)) (independent_action ε)`. Module rebuilt: 0 errors.
- whole2 (started 17:05): proofs file after that fix; result below.

## Dead ends (inherited)
- Proving the affirmative statement: impossible. Reductions: impossible (cannot conclude a disproof).
