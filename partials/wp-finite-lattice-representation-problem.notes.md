# Relay notes for wp-finite-lattice-representation-problem (prize: )


## Leg 2: fable  (00:21, 8 min, ended: exit)
File stats: proved lemmas 12, sorries 1, lines 156 (was 0 / 1 / 10)
# notes_fable: wp-finite-lattice-representation-problem (relay leg 2, 29 Nov 2026)

## Verdict: STALLED. Proof file now = compiled helper block + OMA.solution proved from ONE sorry lemma (subgroup_interval_core). Sorry count 1 -> 1.

## What the target is
- OMA.solution = AFFIRMATIVE finite lattice representation problem (FLRP): every finite nonempty
  lattice L is order-isomorphic to the full congruence lattice of a finite algebra.
- Checked the Lean statement: faithful, no loophole. IsCongruence is the standard compatibility
  condition, the order on Setoid A is inclusion, A may be any finite type (empty allowed, gives the
  1-element lattice), any index type of operations (changes nothing on a finite carrier).
- Small lattices are all representable (classical), so there is no cheap counterexample either.

## Why it cannot be closed here
- FLRP is the Palfy-Pudlak problem, open since 1980.
- OpenAI (openai/math, two manuscripts dated 24 Sep 2026, unrefereed) claims the answer is NEGATIVE:
  there is a finite lattice that is not Con(A) for any finite algebra A. If that holds, OMA.solution
  is FALSE and only OMA.disproof can ever be accepted. The driver told this leg to keep OMA.solution.
- Local copy: /workspace/left-to-solve/ext/openai-math
  - preprints/A-Negative-Solution-to-the-Finite-Lattice-Representation-Problem-September-24-2026
    (build/sections/*.tex, about 6600 lines; route: Palfy-Pudlak, shows a finite lattice that is not
    an interval [D,G] in any finite group; heavy finite group theory). NOT formalized.
  - preprints/Finite-Congruence-Lattices-Characterization-and-Undecidability-September-24-2026
    (colored-graph criterion + undecidability, negative answer as a corollary).
  - Lean actually present (lean/docs/206.md): ONLY the colored-graph criterion
    OAI.FiniteCongruence.graph_criterion : Representable Lat <-> HasGraphWitness Lat
    (lean/OAI/Algebra/Universal/{Congruence,Coset,GraphCriterion,GraphDecidability}.lean, about 730
    lines, no sorry, toolchain v4.34.1; ours is v4.33.1). lean/OAI/GroupTheory/FiniteLattice/* holds
    only helper lemmas (CommonCore etc.), not the negative theorem.
  - So there is NO Lean proof to port, in either direction.

## Dead ends (do not repeat)
- Looking for a loophole in the statement: none (see above).
- Porting openai/math: the formalized part is an equivalence, it does not decide the target.
- A reduction of the affirmative statement to the graph criterion (every finite lattice has a graph
  witness) or to subgroup intervals has a hypothesis that OpenAI claims is false. Not worth a leg.

## If someone wants to continue
- Right target is OMA.disproof (not this file's theorem): port graph_criterion with a CREDIT header
  (openai/math, Apache-2.0), bridge the site definition to OAI.FiniteCongruence.Representable
  (pick a finite subfamily of operations, carrier Fin n with n > 0; empty carrier gives the 1-element
  lattice which Fin 1 also represents), then formalize a concrete non-representable lattice: that
  last step is the whole negative-solution paper and is far beyond a relay leg.

## What compiled this leg (proofs file, direct lake env lean compile, 6 s, only warning = the one sorry)
All in namespace OMA.FLRPAux, own work, no external Lean used:
- tOp, isCongruence_iff, congOf, qmap_smul, congOf_compat, subOf, mem_subOf, le_subOf,
  congOf_mk_iff, subOf_congOf, congOf_subOf, intervalEquiv, intervalEquiv_mono,
  intervalEquiv_symm_mono
- representable_of_subgroup_interval : for a finite group G (G : Type), D : Subgroup G and
  e : L ≃o Set.Ici D, the lattice L is the congruence lattice of the finite algebra G / D with all
  left translations as unary operations (index type G, arity 1). Classical, TRUE, fully proved.
- OMA.solution is proved from ONE sorry lemma:
  subgroup_interval_core (L : Type) [Lattice L] [Finite L] [Nonempty L] :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (D : Subgroup G), Nonempty (L ≃o Set.Ici D)

## Exact remaining gap
- subgroup_interval_core = the Palfy-Pudlak (1980) form of the problem; globally equivalent to the
  target. Open since 1980 and CLAIMED FALSE by the OpenAI manuscripts (Theorem main:group of the
  negative-solution paper). Do not try to prove it; sorry count cannot drop below 1 on this route.
- Sorry count: 1 before, 1 after (moved from OMA.solution to subgroup_interval_core).
- Scratch copy of the helper block alone (no sorry): .oma/scratch/flrp_interval.lean.

## Lean tips learned
- The statement olean exists locally: cd /workspace/left-to-solve/repo/.oma/formal-conjectures &&
  lake env lean <absolute path> compiles the proof file in about 6 s.
- A structure-instance def with an unsynthesized underscore placeholder becomes a whole-body sorry
  and later defeq checks against it fail; give the proof arguments explicitly.
- rw [h] closes r x x goals for a Setoid by itself (refl), so a following exact errors with no goals.
