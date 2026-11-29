# Relay notes for erdos-336 (prize: )


## Leg 2: fable  (08:06, 16 min, ended: exit)
File stats: proved lemmas 220, sorries 1, lines 5738 (was 0 / 1 / 10)
# erdos-336 notes (fable, relay leg 2, 29 Nov 2026, last update 08:06)

Target: h(r)/r^2 -> 1/3 (faithful; needs the full Snyder + GPT-5.6 upper bound, not just Grekos/Nash).

## Approach
Port of the only known proof: local clone /workspace/left-to-solve/ext/plby-lean-proofs/src/latest/ErdosProblems/Erdos336/
(Apache-2.0, Lean 4.33.0 vs our 4.33.1; final theorem Erdos336.problem336 : HasProblem336Value (1/3) in
Problem336Solution.lean) + a bridge from the plby statement to OMA.S_erdos_336.main. CREDIT header is in the file.

## What compiled (proofs/erdos-336.lean, 221 KB, direct lake env lean 18 s, ONE sorry, lint clean except sorry)
- 54 port modules up to EventualConditionalFinal, inlined one section per module (MODULE marker comments):
  defs (Basic), existence of the extremal function, lower bound 1/3 (LowerAsymptotic), and
  problem336_of_eventual_cyclicRemovalUpperThird : HasEventualCyclicRemovalUpperThird -> HasProblem336Value (1/3).
- namespace OMA.E336Bridge: rep_iff, exact_iff, atMost_iff, set_eq, h_eq (all proved).
- Erdos336.problem336 and OMA.solution proved from the one open lemma.
- Backup of the earlier bridge-only version: .oma/scratch/e336/v1_bridge_only.lean.

## Exact remaining gap
theorem Erdos336.eventualCyclicRemovalUpperThird : HasEventualCyclicRemovalUpperThird  (sorry), i.e.
exists M, (eventually CyclicRemovalBound h (M h)) and M h / h^2 -> 1/3, a finite statement about ZMod N
(CyclicRemovalBound, GroupRepExactly). The other 119 port modules prove it (chain in Problem336Solution.lean:
problem336_of_stableHighPowerStructureV3, stableHighPowerStructureV3_of_rectifiableThreeMinusThree,
rectifiableThreeMinusThree_of_fullyPrimitive, fullyPrimitiveRectifiableThreeMinusThree).

## Measured port facts (tools in .oma/scratch/e336/)
- inline.py OUT [TOP_MODULE]: topological inliner (strips comments, imports, module-system lines, the 4 blanket
  set_option lines; wraps each module in section/end; PATCHES list holds textual fixes). assemble.py BODY OUT builds
  the proof file (header + body + core stub + bridge.lean). closure.py -> closure_sizes.txt.
- Full closure: 173 modules, 896 KB stripped. test_full.lean (import Mathlib + body) compiles in 71 s wall
  (5 min CPU) WITHOUT the backward.* options. First run: 11 errors (+1 in the 54-module slice). Five are fixed
  in inline.py (PATCHES, PATCHES2, one regex). Rerun at 08:06 (log test_full2.log): 7 errors left, listed in
  full_errors.txt (module :: decl :: line): SubgroupEndpointIndex card_endpointQuotient_subgroup,
  FrequencyQuotient exists_frequency_quotient, EndpointClassSumset endpointClassInImage and
  card_endpointClassInImage_le_slice, CosetDeficiencySum quotientFiberFinset and card_quotient_fiber_le_subgroup,
  EndpointVerticalBoundaryCoset endpoint_fibers_single_vertical_cosets (mostly mem_filter / unsolved-goal-after-simp).
- Dead code: dep_tail.lean (scratch only, prints DEP lines) + prune.py: 643 of 823 declarations are needed by
  problem336; pruned body is 740 KB (body_pruned.lean, not yet recompiled).

## Blockers for an accepted full proof (tools/lint.py)
1. SIZE: cap 512 KiB per file; smallest form found is about 740 KB. Needs either a line for erdos-336 in
   tools/large_proofs.txt (organisers add it when shown that the smallest verified form is larger; precedent
   tarski-finite-basis-semigroups 2048) or a reduction chain (each file under 512 KiB).
2. Kneser dependency (ErdosProblems/Erdos13/Erdos13MulStab.lean + Erdos13Kneser.lean, Baksys-Dillies, in the
   closure of the remaining modules only): 57 @[to_additive] attributes and 2 local notation lines; lint allows
   only @[simp] and bans notation. Needs an additive rewrite or a Multiplicative transfer of the few used results.
3. set_option exponentiation.threshold 300 in (1 use) and set_option linter.dupNamespace false in (1 use) are banned.
4. The 7 remaining errors in full_errors.txt (small: unsolved goals after simp, mem_filter type mismatch, one rw).

## Next steps (in order)
a. Fix the 7 remaining errors (add to PATCHES2 in inline.py), rerun inline.py body.lean, compile test_full.lean (71 s).
b. Replace Kneser to_additive / notation, drop the 2 set_options.
c. Assemble full file (assemble.py with core stub removed), direct compile; then ask the owner to request a
   large_proofs.txt line for erdos-336 (about 800 KiB), or cut it into a reduction chain.

## Dead ends
- A one-file accepted proof under the 512 KiB cap: not possible (740 KB after dead-code pruning).
- Do not kill a compile with pgrep -f on the command text: it matches the calling shell itself.
