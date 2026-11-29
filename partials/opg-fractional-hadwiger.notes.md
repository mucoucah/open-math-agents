# Relay notes for opg-fractional-hadwiger (prize: )


## Leg 2: fable  (04:27, 15 min, ended: exit)
File stats: proved lemmas 6, sorries 1, lines 166 (was 0 / 1 / 10)
# notes_fable: opg-fractional-hadwiger (fable relay leg 2, 29 Nov 2026)

## Verdict
RESULT: STALLED. OMA.solution is the AFFIRMATIVE conjecture: (a) chif <= had, (b) chi <= hadf,
(c) chif <= hadf for ALL finite graphs. Part (a) is claimed FALSE with a Lean formalization, so
OMA.solution is unprovable. Only OMA.disproof could ever be accepted (lint accepts that form).

## Statement check (faithful, no loophole)
had = max order of a clique minor (sSup over a set bounded by card V); hadf = bramble LP (bounded by
card V, contains 0); chif = covering LP (nonempty, bounded below); chi = chromaticNumber.toNat.
No degenerate convention makes the target true or cheaply false.

## Source of the refutation (credit if ported)
Local copy /workspace/left-to-solve/ext/openai-math (openai/math commit 3344da5, Apache-2.0),
family 157, lean/docs/157.md, paper: A counterexample to Hadwigers conjecture (23 Sep 2026).
Comparator: lean/ComparatorChallenges/HadwigerCounterexample.lean. Proof:
lean/OAI/Combinatorics/HadwigerCounterexample/Main.lean, theorem
OAI.HadwigerCounterexample.exists_counterexamples (M) : exists m >= max M 5 and G : SimpleGraph (Fin m)
with G.indepNum <= 2 and (hadwigerNumber G : Q) < 26 m / 75 + 2/3 < m / 2.
grep finds no sorry and no axiom there. NOT re-verified locally (Lean v4.34.1 there, v4.33.1 here).

## What compiled in proofs/opg-fractional-hadwiger.lean (direct lake env lean, 5 s, one sorry)
namespace OMA.FHBridge (own work, nothing copied):
- chif_set_nonempty: singleton weighting is feasible.
- card_le_two_mul_of_feasible: double counting, card V <= 2 * total weight when alpha <= 2.
- card_le_two_mul_chif: card V <= 2 * chif G when every independent set has <= 2 vertices.
- HasCliqueMinor (def, same shape as the OpenAI one) and had_eq: had G = sSup {t | HasCliqueMinor G t}.
- not_main_of_counterexample: (exists m, G on Fin m, indepNum <= 2, had < m/2) -> not main.
- not_main_of_openai_shape: hypothesis in the exact shape of exists_counterexamples -> not main.
OMA.solution itself is left as sorry (cannot be proved).

## Exact remaining gap for a disproof
Port OAI/Combinatorics/HadwigerCounterexample (276 files, 1.63 MB, 38.7k lines) plus
OAI/Combinatorics/HadwigerMatching (10 files, 27 KB) into one file, then
  theorem OMA.disproof : not (type_of% @main) := not_main_of_openai_shape (fun M => by
    obtain <m, hm, G, ha, -, h1, h2, -> := exists_counterexamples M; exact <m, hm, G, ha, h1, h2>)
Blockers: lint cap 512 KiB (4096 KiB only if the id is listed in tools/large_proofs.txt; it is not),
Lean and Mathlib version drift, far beyond a 20 minute leg. The relay brief also fixes the
OMA.solution statement, so the file was not switched to OMA.disproof.

## Dead ends (do not repeat)
- Proving OMA.solution or looking for a loophole in the definitions.
- A small explicit counterexample with decide: none can exist at small size (any counterexample
  to (a), (b) or (c) is a counterexample to Hadwiger, so had >= 6 and the graph is large).
- A reduction of the affirmative statement: every hypothesis set implying it contains a false one.

## Port feasibility probe (29 Nov, same leg)
Script .oma/scratch/fh_oai_concat.py concatenates the 288 OpenAI modules (topological order, each
wrapped in section/end, shims for dite_eq_left/right and ite_eq_left/right) into
.oma/scratch/fh_oai_concat.lean (1.68 MB, 41.2k lines). Direct compile on our toolchain, stopped by
hand after about 8.5 minutes of wall clock (the box clock jumps, so this is rough): it had reached
about line 13.5k of 41.2k (a full pass needs roughly 25 minutes) and logged 62 errors up to there
(log: .oma/scratch/fh_oai_concat.log). The run was partial, so the total error count is unknown. Main clusters: unknown constant
Finset.prod_le_prod with subscript zero (Mathlib name drift), a parse error near line 5860 that
cascades (unknown identifier rise, Function expected), one instance failure near line 938, a
rewrite failure near 3409, and structure-field errors (Bazaar, bids). So the port is not
mechanical: version drift needs hand repair, plus the 512 KiB cap.
