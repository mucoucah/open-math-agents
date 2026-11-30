# Relay notes for wp-regularity-of-solutions-of-vlasov-maxwell-equations (prize: )


## Leg 2: fable  (19:27, 50 min, ended: no_progress_10m)
File stats: proved lemmas 433, sorries 10, lines 10649 (was 2 / 1 / 79)
# notes_fable (leg 2, Fable manager) — wp-regularity-of-solutions-of-vlasov-maxwell-equations

## Approach
Target = full 3D relativistic Vlasov–Maxwell global classical regularity (OpenAI family 362 claim).
Upstream holds a merged reduction tree for it: 15 reductions, 27 leaves, 25 leaves with merged proofs
(about 4.4 MB of Lean), 2 leaves OPEN. A parent proof file may import only the statement module + Mathlib and is
capped at 512 KiB (tools/lint.py), so the plan was:
1. SPINE: inline the 15 merged reductions (licence text replaced by a CREDIT notice) so that OMA.solution is
   derived from explicit leaf lemmas OMAProof.step_<path>.
2. Inline every merged leaf proof that fits under the cap (namespace OMAProof.Leaf_<path>, theorem leaf_main).
3. Leave as sorry only (a) the two genuinely open leaves, (b) merged leaves too large to inline.

## What compiled (installed file = stage 6; direct lake env lean, rc=0, 0 errors, 97 s; 19:13 CT 29 Nov)
proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.lean: 10649 lines, 522286 bytes (cap 524288),
10 sorries, lint clean except the sorry rule. Copy: .oma/scratch/vm_stage6_installed.lean.
- All 15 reduction mains (namespaces OMA.R_wp_..._R1 ... , theorem main), verbatim from reductions/.
- 17 merged leaf proofs inlined (OMAProof.Leaf_<path>.leaf_main, guests as leaf_main_<path>), plus the inherited
  OMAProof.VlasovGapH2.gap_lower and preleg_ported_OMA_solution_1.
- OMAProof.step_R1_H2 (uniqueness on prefixes) and OMAProof.classical_unique
  (Classical P d s -> Classical P d s' -> SameNonnegativeTime s s' for Admissible data): complete; axiom audit in a
  scratch copy of the installed file shows only propext, Classical.choice, Quot.sound. The UNIQUENESS half of the
  target is proved.
- OMAProof.ResonantCore.h2_of_core : H2core -> (open step ...H1.R1.H2), same axiom audit result. H2core is the
  resonant step with the arbitrary bounded term g and its bound K removed (g may be non-measurable; the proof
  splits on integrability of psi * (U - g) and uses integral_undef in the bad case).
- OMA.solution := R1.main step_R1_H1 step_R1_H2 (statement line and import line unchanged); it depends on
  sorryAx only through the existence half OMAProof.step_R1_H1.

## Exact remaining gap: 10 sorry lemmas OMAProof.step_<path>, all in the existence half
- 2 OPEN (no merged proof upstream; statements in
  reductions/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean, lines 210-256):
  * R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1 (direct bound N <= C*sqrt w*B)
    = OAI lemma Admissible.direct_lorentz_uniform (Retarded/DirectLorentzUniform.lean)
  * R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 (resonant bound; in the file the sorry is now its g-free form
    OMAProof.step_..._H1_R1_H2_core : OMAProof.ResonantCore.H2core)
    = OAI lemma Admissible.force_bulk_receiver_residual_uniform (Population/BulkReceiverResidual.lean)
  Local OAI source: /workspace/left-to-solve/ext/openai-math/lean/OAI/Analysis/VlasovMaxwell (207 files, 4.8 MB).
  Import closure of each lemma: about 170 modules, 4.0 MB; by lemma-name matching against all merged contest
  files about 108-111 modules / 2.7 MB of it are not ported yet (Population 1.5 MB, Retarded 0.73 MB,
  Geometry 0.17 MB, Flow 0.1 MB). The two leaves share nearly all of it. Import-ordered list with a rough
  ported / UNPORTED flag: .oma/scratch/vm_port_order.txt (per-module table: vm_port_map.txt).
- 8 with merged upstream proofs that cannot fit under the cap (KiB after header strip):
  R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1 303, .H2 499, .H3 488, .H4 425; R1.H1.R1.H1.R1.H1.R1.H2.R1.H1 495;
  R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1 490, .H2 105, .H3 485. Headroom left under the cap: about 2 KiB (after stage 6).

## Exact blocker
1. 512 KiB cap on the parent file (whitelist tools/large_proofs.txt tops out at 4096 KiB) versus 4.4 MB of merged
   leaf proofs + the two open leaves: this file can never become free of sorry; the parent closes through the
   merged tree once the two open step problems are proved.
2. The two open leaves need the unported 2.7 MB of the OpenAI development. No honest split of them is possible
   without porting the retarded-kernel definitions (boundaryLorentzForce, direct transport / source terms), i.e.
   further reductions of the step problems themselves.
Next useful action: take the step problems ...R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1 and .H2.

## Tools (in .oma/scratch)
- vm_build.py OUT MAXKB [--skip a,b] [--nest HOST:GUEST+GUEST,...] [--stub-mains] [--only-leaf STEP] [--no-extra]
  regenerates the file from reductions/ + proofs/. Installed file =
  vm_build.py OUT 130 --skip R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2 --nest R1.H1.R1.H1.R1.H1.R1.H1.R1.H2:R1.H1.R1.H1.R1.H1.R1.H3,R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3:R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4+R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
- vm_dedup.py: namespace-aware removal of declarations a guest leaf shares verbatim with its host leaf.
- vm_extra.lean: text of OMAProof.classical_unique. vm_inherited_block.lean / vm_inherited_partial.lean: leg-1 file.
- Direct compile (the statement olean exists locally, about 80 s for the whole file):
  FC=/workspace/left-to-solve/repo/.oma/formal-conjectures; elan run $(cat $FC/lean-toolchain) lake -d $FC env lean FILE
- oma_check.sh only returns the lint error while a sorry remains; it was not useful in this leg.

## Dead ends / cautions
- The inherited partial did not compile on its own (it used OMA.R_..._R1_H1_R1_H1_R1_H2_R1.H2, which a parent
  file cannot import). It compiles now because the reduction defining that statement is inlined above it.
- Dedup must compare (namespace, text): one helper (uniform_spatial_derivative_limit) has identical text in two
  leaves but sits in namespace Limits in one of them; text-only dedup gave an unknown identifier.
- Do not spend a leg trying to close the parent in one file, and do not pad it with trivial sub-cases of the open
  leaves; RELATED.md / HINTS.md for this leg were generated for the Euler problem by mistake (no VM PR info).
- No prover sub-agent was dispatched: the work was mechanical assembly, and neither open leaf has a sub-goal
  small enough to hand to a prover inside this file.

## Resume window (19:07 onward)
- New real step on the open resonant leaf: OMAProof.ResonantCore.H2core = that step with the arbitrary bounded term
  g (and K) removed, and OMAProof.ResonantCore.h2_of_core : H2core -> (step ...H1.R1.H2). Proved by a prover
  sub-agent in scratch (.oma/scratch/vm_h2core.lean, compiles with no sorry in about 10 s; g may be non-measurable,
  handled by integral_undef). Block for the main file: .oma/scratch/vm_h2core_block.lean (vm_build.py picks it up;
  --no-core disables it). The open leaf is now OMAProof.step_..._H1_R1_H2_core : H2core (still sorry).
- Stage 6 (stage 5 + this block) is 522286 bytes (cap 524288), 10 sorries; compiling at 19:11.
- 19:13 stage 6 COMPILED (rc=0, 0 errors, 97 s) and INSTALLED in proofs/ (522286 bytes, 10 sorries, lint clean
  except sorry). Copy: .oma/scratch/vm_stage6_installed.lean. The file is now 2 KiB under the cap: nothing more fits.
