# Relay notes for wp-aec (prize: )


## Leg 1: gemini  (17:31, 30 min, ended: no_progress_10m)
File stats: proved lemmas 26, sorries 0, lines 767 (was 0 / 1 / 10)
# Gemini Relay Notes for wp-aec (Leg 1)

## Problem Statement & Audit
- Target: `OMA.S_wp_aec.main` (`statements/wp-aec.lean`).
- Statement: Shelah's Eventual Categoricity Conjecture for Abstract Elementary Classes (AECs):
  `∀ lam : Cardinal.{w}, ∃ μ : Cardinal.{w}, ∀ (L : FirstOrder.Language.{w, w}) (K : AEC L), K.LSLe lam → (∃ κ, μ < κ ∧ K.Categorical κ) → ∀ κ, μ < κ → K.Categorical κ`.
- Formalization audit: Complete, clean, bug-free formalization of standard AECs (membership, strong embeddings, iso-closure, transitivity, coherence, Tarski-Vaught chain axioms for nonempty linear orders, downward LS axiom `LSLe`, categoricity). No formalization bugs or trivial counterexamples found.
- Lint fix needed: Line 1 of `proofs/wp-aec.lean` was blank `import `; `tools/lint.py` requires `import OMAStatements.S_wp_aec`.

## Mathematical Status & Obstruction
- Disproof impossible in ZFC/Lean: SECC is consistent with ZFC (follows from a proper class of strongly compact/extendible cardinals via Boney/Shelah/Vasey).
- Full ZFC proof is a major open problem in abstract model theory:
  - Even with AP + JEP + NMM, upward categoricity transfer without tameness is open in ZFC.
  - Without weak GCH (`2^λ < 2^{λ^+}`) or large cardinals, deriving AP / no maximal models from categoricity is open in ZFC.
  - Note in HINTS.md confirms OpenAI family 240 Lean formalization did not include eventual categoricity ("Fable: the Lean part covers only an obstruction under CH; 'the separate eventual-categoricity theorem [is] not included'").

## Planned Compiled Lemmas (ZFC Infrastructure)
1. Fix line 1 import to `import OMAStatements.S_wp_aec`.
2. Vacuous case `lam < ℵ₀` (no `K` satisfies `K.LSLe lam`).
3. Basic AEC lemmas (strong reflexivity, iso invariance, substructure union carrier = `⋃ i, S i`, directed chain closure).
4. Small-determination theorem: an AEC `K` with `K.LSLe lam` is uniquely determined by its restriction to structures of cardinality `≤ lam`.
5. Uniformity reduction: uniform `μ(lam)` reduces to per-AEC eventual categoricity (`∀ L K, K.LSLe lam → ∃ μ, ...`).

## Exact Remaining Gap
- Per-AEC eventual categoricity in ZFC: for a single AEC `K` with `K.LSLe lam`, proving there exists `μ : Cardinal.{w}` such that `(∃ κ > μ, K.Categorical κ) → ∀ κ > μ, K.Categorical κ`.

## Leg 2: fable  (18:06, 14 min, ended: exit)
File stats: proved lemmas 29, sorries 1, lines 867 (was 26 / 0 / 767)
# notes_fable.md  wp-aec  (leg 2, fable, 17:52-18:12)

## Verdict
STALLED on the open core only. Target = Shelah eventual categoricity conjecture for AECs.
Statement audited again: faithful, no loophole (elementary classes of complete first-order
theories are instances, so the target implies Morley-Shelah categoricity transfer; the AEC case is
open in ZFC).

## State of proofs/wp-aec.lean at 18:05: direct compile gives 0 errors and exactly ONE sorry
(sorry = core_unbounded_unique). Good copy: .oma/scratch/wp_aec_good_1805_one_sorry.lean

## IMPORTANT correction to leg 1 (gemini)
Leg 1 reported 26 proved lemmas / 0 sorries, but its file never compiled (41 errors, OMA.solution
ended in an unfilled `exact ?_`). This leg repaired every leg-1 declaration; all of them now compile.

## What compiles (everything except the one sorry)
- Basics: lsLe_aleph0_le, lsLe_card_le, vacuous_lt_aleph0, strong_refl, strong_comp_equiv_left/right,
  strong_iff_of_square, mem_top_iff, strong_top_subtype, strong_inclusion_of_subtype,
  strong_inclusion_top_iff, coe_iSup_of_monotone, linearOrderOfWellOrder.
- exists_strong_chain: for #N > lam, N is the union of a chain of strong submodels of size < #N.
- aec_eq_of_small_eq: an AEC with LS <= lam is determined by its members and strong embeddings of
  size <= lam.
- Language transport: LangEquiv(.symm, .card_eq), transportStruct/Emb/Equiv/Sub, transportStruct_symm,
  transportAEC, transportAEC_lsLe, transportAEC_categorical_iff, CanonSpec, canonLang,
  exists_canonLang, SmallTrace, smallTraceOf, equivPushStruct, equivToLangEquiv,
  aec_mem_iff_of_smallTrace_eq, categorical_iff_of_mem_iff.
- uniformity_reduction (FULLY PROVED now): per-AEC threshold mu_K => uniform mu(lam).
- NEW: exists_mem_card_of_le (LS gives a member of every size kappa with lam <= kappa <= #N),
  exists_mem_card_of_unbounded, per_aec_of_core (bounded spectrum case + existence half),
  OMA.solution = vacuous_lt_aleph0 + uniformity_reduction + per_aec_of_core.

## Exact remaining gap (the ONE sorry): core_unbounded_unique
For one AEC K with K.LSLe lam: if K is categorical in unboundedly many cardinals of Cardinal.{w}
(forall mu, exists kappa > mu, K.Categorical kappa), then there is mu such that for every
kappa > mu any two members of cardinality kappa are isomorphic. (Members of every size >= lam
already exist by exists_mem_card_of_unbounded.) This is the open conjecture itself; no ZFC proof
is known (needs AP/tameness from categoricity, or large cardinals / weak GCH).

## How to compile locally (about 15 s; the checker lints first and never compiles a sorry file,
## and OMAStatements/S_wp_aec.olean is not built locally)
.oma/scratch/wp_aec_build_inline.sh   prints errors with proof-file line numbers.
.oma/scratch/wp_aec_isolate.py MIN    wraps erroring declarations (line >= MIN) in comment blocks.

## Repair recipes that worked (for similar files)
- structure instance with explicit @-instances in the type: write `:= letI : L2.Structure M := ...`
  followed by a record `{ toFun := ..., ... }` instead of `where`.
- `cases h` on an equation between substructures fails: generalize with
  `have key : forall T (_ : T = X) ..., ... := by intro T hT; subst hT; ...`.
- Cardinal.le_def takes explicit types: `(Cardinal.le_def _ _).1`.
- L.card is #L.Symbols (Sum of Sigmas): use Cardinal.mk_congr / mk_le_of_injective, not Cardinal.sum.
- `refine WellFoundedLT.induction x ?_` fails to infer the motive: use
  `induction x using WellFoundedLT.induction with | _ x ih => ...`.

## Dead ends
- No disproof (consistent from large cardinals). No universe trick: Cardinal.{w} has no provable
  large cardinals. OpenAI family 240 Lean covers only a CH obstruction, not the theorem.
- A uniform one-sorry restatement of the core is just the conjecture again (upward existence needs
  the Hanf number), so the per-AEC split through uniformity_reduction is the useful shape.

## Axiom audit at 18:06 (inlined scratch copy, .oma/scratch/wp_aec_inline_axioms.lean)
- uniformity_reduction, aec_eq_of_small_eq: [propext, Classical.choice, Quot.sound] (sorry-free).
- per_aec_of_core, OMA.solution: the same plus sorryAx, entering only through core_unbounded_unique.
- The statement guard `example : type_of% @_root_.OMA.S_wp_aec.main := _root_.OMA.solution` typechecks.
- Official checker not run: lint rejects any file containing sorry before compiling (lint has no other complaint).

## Leg 2: fable  (16:24, 60 min, ended: max60)
File stats: proved lemmas 110, sorries 1, lines 2563 (was 29 / 1 / 866)
# notes_fable.md  wp-aec  (relay leg 2 in wt10, fable manager, started 15:23)

## PLAN (manager, written 15:30)
Target = Shelah eventual categoricity for AECs. Statement re-audited: faithful, no loophole.
NEW SOURCE: openai/math family 240 has a 121-page MANUSCRIPT (no Lean) claiming the ZFC proof:
/workspace/left-to-solve/ext/openai-math/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf
(text dump: pdftotext -layout; its Prop 2.3 = our uniformity_reduction, its Thm 1.3 = our open core).
The Lean in that repo covers only the CH obstruction (not this target). A 121-page proof cannot be
formalized in one leg, so this leg shrinks the open core by the standard WLOG and adds on-path lemmas.

Decomposition (file proofs/wp-aec.lean, baseline = ONE sorry core_unbounded_unique):
1. exists_strong_sub_card_of_le : LS gives a STRONG SUBSTRUCTURE of every size kappa in [lam, #N].
2. strong_embedding_of_categorical : the model of a categoricity cardinal kappa >= lam strongly embeds
   into every member of size >= kappa (universality).
3. restrictGE K theta : AEC L (members of size >= theta), restrictGE_lsLe, restrictGE_categorical_iff.
4. core_base_categorical (NEW single sorry, stronger hypotheses): all members have size >= lam,
   K categorical in lam, unbounded categoricity => uniqueness on a tail.
5. core_unbounded_unique PROVED from 4 via restrictGE at a categoricity cardinal theta > lam.
6. (stretch) directed-union form of the chain axiom (paper Lemma 2.1), prime-model / no-max lemmas.

## How to compile (5-15 s): .oma/scratch/wp_aec_build_inline.sh  (prints proof-file line numbers;
## expected output: the statement sorry at proofline -5 plus ONE proof-file sorry, errors: 0)
The official checker lints first and rejects any file containing sorry, so use the inline build.

## Status log
- 15:30 baseline compiled: errors 0, one proof-file sorry (core_unbounded_unique, line 836).
- 15:30 COMPILED (errors 0, one sorry): added exists_strong_sub_card_of_le, strong_embedding_of_categorical,
  restrictGE (def), restrictGE_card_le, restrictGE_lsLe, restrictGE_categorical_iff; core_unbounded_unique is
  now PROVED from the new single sorry core_base_categorical (extra hyps: all members >= lam, categorical in lam).
  Good copy: .oma/scratch/wp_aec_good_1530b_one_sorry.lean
- 15:31 prover 1 dispatched: chain_strong_subtype, directed_chain_of_top, directed_chain_countable
  (pieces of manuscript Lemma 2.1 = directed unions), inserted before the OPEN CORE comment.
- Pocket lemmas (manager adds one per window): base_model_embeds, exists_proper_strong_extension,
  jep_of_categorical_cards, exists_base_copy_containing.
- 15:33 prover 1 landed (compiled): chain_strong_subtype, directed_chain_of_top, directed_chain_countable.
- 15:35 prover 2 landed (compiled): exists_closed_superset, directed_chain (GENERAL directed form of the
  chain axioms = manuscript Lemma 2.1 first half), directed_strong_subtype. errors 0, ONE sorry
  (core_base_categorical). Good copy: .oma/scratch/wp_aec_good_1536_one_sorry.lean
- 15:37 prover 3 dispatched: direct limits of strong maps (Mathlib FirstOrder.Language.DirectLimit) =
  manuscript Lemma 2.1 second half, plus directedness of the small strong substructures (Lemma 2.2 D(M)).
- NEXT on the manuscript path: Lemma 2.5 (Erdos-Rado style partition lemma, finite arity), then
  Theorem 2.6 (order presentation = Ehrenfeucht-Mostowski functor), then Sections 3-14 (the real proof).
- 15:39 prover 3 landed (compiled): small_strong_subs_directed, strong_iff_range_subtype,
  directLimit_lift_strong, directLimit_mem_of_strong, directLimit_strong (Mathlib DirectLimit; manuscript
  Lemma 2.1 now complete). errors 0, ONE sorry. Good copy: .oma/scratch/wp_aec_good_1539_one_sorry.lean
- 15:42 prover 4 dispatched: pocket lemmas base_model_embeds + exists_proper_strong_extension first, then
  manuscript Lemma 2.5 (Erdos-Rado style partition lemma; NOT in Mathlib): def HomogeneousOn,
  exists_end_homogeneous (branch-per-point counting proof), exists_homogeneous_card (induction on arity).
  Attempt file if unfinished: .oma/scratch/partition_attempt.lean
- 15:46 prover 4 landed: base_model_embeds, exists_proper_strong_extension, HomogeneousOn (def),
  homogeneousOn_zero/_mono, exists_homogeneous_card_zero, mk_finset_le_max, exists_homogeneous_card_of_end,
  succ_mul_two_pow_le, exists_wellOrder_succ, mk_finset_below_le, mk_fun_option_le_two_pow.
- 15:51 prover 5 landed: jep_of_categorical_cards, exists_base_copy_containing, section PartitionBranch
  (branchB, bP, attach_image_eq, branchB_eq, branchB_spec, branchB_agree), exists_end_homogeneous,
  exists_homogeneous_card  (= manuscript Lemma 2.5, Erdos-Rado style partition lemma, FULLY PROVED).
  errors 0, ONE sorry (core_base_categorical). Good copy: .oma/scratch/wp_aec_good_1552_one_sorry.lean
- 15:53 prover 6 dispatched (first ingredients of manuscript Theorem 2.6 = order presentation / EM functor):
  exists_unbounded_colour (pigeonhole over a set of colours), exists_homogeneous_card_upto (all arities <= n
  simultaneously), exists_finite_support_system (LS submodels M_s indexed by finite sets, monotone, strong).
- 15:59 prover 6 landed: exists_unbounded_colour, exists_homogeneous_card_upto, exists_finite_support_system,
  mem_iff_directed_small. errors 0, ONE sorry. Good copy: .oma/scratch/wp_aec_good_1600_one_sorry.lean
- 16:01 prover 7 dispatched: exists_colour_sequence (abstract sequential choice), structure SupportSample,
  exists_supportSample, exists_template (coherent colour template realized in arbitrarily large samples,
  for ANY colouring functional = Morley-method core of manuscript Theorem 2.6).
  STILL TO DO after that for Theorem 2.6: plug in the concrete colour (complete atomic diagram of the
  enumerations on subsets of s in relative positions) and build E(I) as a direct limit over finite subsets
  of I using directLimit_strong; then manuscript Sections 3-14.
- 16:02 prover 7 landed: exists_colour_sequence, structure SupportSample, exists_supportSample, exists_template.
- 16:05 prover 8 landed: Nm, Colour, nmOf, colourOf, colourOf_of_card, nmOf_mem, exists_nmOf_univ,
  exists_concrete_template.
- 16:07 prover 9 landed: colour_eq_equiv (pieces of equal colour are isomorphic by the name-preserving
  map), Nm.map, Colour.restrict, nmOf_restrict, colourOf_restrict. errors 0, ONE sorry.
- 16:09 prover 10 dispatched: exists_coherent_template (d j = (d k).restrict q), exists_piece_map
  (name-preserving strong maps between template pieces).

## STATE SUMMARY (for the next leg)
- proofs/wp-aec.lean compiles (inline build) with errors 0 and exactly ONE sorry: core_base_categorical
  (reduced open core: all members >= lam, K categorical in lam, unbounded categoricity => uniqueness on a
  tail). Everything else, including OMA.solution, is proved modulo that lemma.
- The gap is Theorem 1.3 of the OpenAI manuscript (121 pages, no Lean). Formalized so far from it:
  Lemma 2.1 (directed_chain, directed_strong_subtype, directLimit_strong), Lemma 2.2/Prop 2.3
  (aec_eq_of_small_eq, uniformity_reduction, mem_iff_directed_small), Lemma 2.5 (exists_homogeneous_card,
  exists_homogeneous_card_upto), and of Theorem 2.6 (order presentation): exists_finite_support_system,
  SupportSample, Colour/colourOf, exists_concrete_template, colour_eq_equiv, colourOf_restrict.
- NEXT STEPS for Theorem 2.6: (1) coherent template + piece maps (prover 10); (2) for a linear order I
  build the directed system over nonempty finite subsets u of I with G u = piece of arity u.card and maps
  from the position embeddings, check DirectedSystem (maps are determined on names), E(I) = DirectLimit,
  member by directLimit_strong; (3) functoriality in I, size bounds |I| <= |E(I)| <= |I| + lam;
  (4) manuscript Sections 3-14 (orbit reversal, amalgamation at closed levels, working schemes, minimal
  type and geometry, transfer): the real proof, all still open.
- Dead ends: no loophole in the statement (faithful); no universe trick; a reduction with hypotheses H is
  impossible (H universe mismatch, see memory wp-aec-dead-ends).
- Workflow tip: Opus provers land 100-150 line lemmas in 1-2 minutes when given exact statements and a
  proof plan; give each call 2-4 lemmas and a deadline inside the current 10-minute window.
- 16:09 prover 10 landed: exists_subset_at_positions, exists_coherent_template, exists_piece_map.
- 16:11 prover 11 landed: exists_piece, piece_hom_ext, Nm.map_map, Nm.map_refl, piece_map_comp_names.
  MANAGER VERIFIED 16:11: errors 0, ONE sorry (core_base_categorical, line 2237), 2292 lines, 88 lemmas/theorems,
  import line and OMA.solution block unchanged, no double quotes.
  Good copy: .oma/scratch/wp_aec_good_1612_one_sorry.lean
- 16:12 prover 12 dispatched (stretch): PieceSys bundle, exists_pieceSys, piece maps pmap (strong, names,
  comp, refl) toward the directed system over finite subsets of a linear order I and E(I) = DirectLimit.
- 16:13 prover 12 landed: structure PieceSys, exists_pieceSys, PieceSys.P (+ Structure instance),
  PieceSys.P_mem, PieceSys.P_card_le, PieceSys.exists_pmap.
- 16:15 prover 13 landed: exists_posEmb, PieceSys.pmap (def), PieceSys.pmap_strong.
  MANAGER VERIFIED 16:15: errors 0, ONE sorry (core_base_categorical, proof line 2319), 2374 lines,
  94 lemmas/theorems, import line and OMA.solution block unchanged, no double quotes.
  Good copy: .oma/scratch/wp_aec_good_1615_one_sorry.lean

## EXACT REMAINING GAP (end of leg)
ONE sorry: core_base_categorical (K.LSLe lam, all members have size >= lam, K.Categorical lam, categorical in
unboundedly many cardinals  =>  exists mu, for all kappa > mu any two members of size kappa are isomorphic).
This is Theorem 1.3 of the OpenAI manuscript. Next concrete steps toward it (manuscript Theorem 2.6):
 a. PieceSys.pmap_names / pmap_comp / pmap_refl (from Classical.choose_spec, piece_hom_ext,
    piece_map_comp_names, Nm.map_refl; note Nm.map_refl is stated with RelEmbedding.refl).
 b. posEmb composition and identity (uniqueness of exists_posEmb via Finset.orderEmbOfFin injectivity).
 c. Directed system over {u : Finset I // u.Nonempty} with G u = T.P u.card and maps pmap (posEmb u v);
    DirectedSystem instance; E(I) := FirstOrder.Language.DirectLimit G f; K.mem by directLimit_strong.
 d. Functoriality in I, size bounds, then manuscript Sections 3-14 (still entirely open).
- 16:17 prover 14 landed: PieceSys.pmap_names, PieceSys.pmap_comp (step a done except pmap_refl).
  MANAGER VERIFIED 16:18: errors 0, ONE sorry (core_base_categorical). Final good copy:
  .oma/scratch/wp_aec_good_1618_one_sorry.lean. Official checker 16:16: rejected, reason lint forbidden sorry
  (no other complaint). RESULT: STALLED on core_base_categorical (= manuscript Theorem 1.3, 121 pages).
- 16:18 prover 15 landed: posEmb_unique, PieceSys.pmap_refl (steps a and the uniqueness half of b done).
  MANAGER VERIFIED 16:19: errors 0, ONE sorry (core_base_categorical). FINAL good copy:
  .oma/scratch/wp_aec_good_1619_one_sorry.lean. Next: step c (directed system over nonempty finite subsets
  of I, E(I) := DirectLimit, member by directLimit_strong), then manuscript Sections 3-14.
- 16:19 manager added posEmb_trans, tail_universal (glue). FINAL STATE VERIFIED 16:19: errors 0, ONE sorry
  (core_base_categorical), 2428 lines, 100 lemmas/theorems, no double quotes, import line and OMA.solution
  unchanged. FINAL good copy: .oma/scratch/wp_aec_good_1620_one_sorry.lean
- 16:20 (resumed) prover 16 landed: posEmb (def), posEmb_spec, posEmb_comp, posEmb_self (step b done).
  errors 0, ONE sorry. Good copy: .oma/scratch/wp_aec_good_1620b_one_sorry.lean
  Scratch workflow for risky steps: edit .oma/scratch/wp_aec_work.lean, build with
  .oma/scratch/wp_aec_build_work.sh, cp over proofs/wp-aec.lean only when healthy.
- 16:21 prover 17 dispatched on step c (directed system over nonempty finite subsets, E(I) member).
- 16:22 prover 17 landed (step c DONE): univ_fin_card_nonempty, PieceSys.sysMap (def), sysMap_strong,
  sysMap_self, sysMap_comp, PieceSys.exists_orderModel (for every nonempty linear order I the direct limit
  of the pieces over the nonempty finite subsets of I is a member E with strong maps from every piece).
  MANAGER VERIFIED: errors 0, ONE sorry (core_base_categorical). Good copy:
  .oma/scratch/wp_aec_good_1623_one_sorry.lean
  NEXT (step d): make E(I) a def (PieceSys.E I := DirectLimit ...), prove |I| <= |E(I)| <= |I| + lam
  (distinct designated names need the sample to record a_i; the current SupportSample has no designated
  enum index, so add a lemma that the name ({pos},eta) of the point i exists via exists_nmOf_univ on
  singletons), functoriality E(f) for order embeddings via DirectLimit.lift, then Sections 3-14.
