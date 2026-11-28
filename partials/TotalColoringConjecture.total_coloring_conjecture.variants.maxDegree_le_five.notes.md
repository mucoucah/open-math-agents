# Relay notes for TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five (prize: )


## Leg 2: codex  (16:16, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 2: codex  (17:13, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: opus  (17:25, 2 min, ended: exit)
File stats: proved lemmas 27, sorries 1, lines 934 (was 0 / 1 / 10)
# notes_opus: TotalColoring maxDegree_le_five (relay leg 1, opus)

Approach: the 10-line stub in the proof file was replaced by OUR earlier partial
(lemmas/partial/...maxDegree_le_five.ref.lean). Header and OMA.solution line kept exactly; `import Mathlib` added as line 2.
Compiles (lake env lean, 45 s) with ONE sorry: `OMATC.core_colorable` (line 907).

Proved lemmas (all compile): Good, totalColorable_of_good, tcn_le, case_zero, case_one,
fin2 (decide over Fin 4), step2, case_two (Delta=2), stepD (greedy add of a vertex with <=2 S-neighbours, D>=3),
reduce_to_core, swapC*, kempe_swap, kempe_component, core_three_closed, case_high (modulo core).

Remaining gap: core_colorable = for 3<=Delta<=5, total (Delta+2)-colouring of every induced S with min degree >=3.
 - Delta=3: proved upstream by another contestant (merged R1.H1, PR 8576; maximal matching M plus list edge-colouring
   lemma lem2 for q=Delta+1 in {3,4}, cycle list colouring cyc_col). HINTS ONLY: re-deriving it is ~900 lines.
 - Delta=4,5: Kostochka 1977/1996. Infeasible. The matching idea needs lem2 for q=5,6, a Vizing-type list statement
   (cyc_col breaks for q>=5); unproven and possibly false.
Dead ends: see memory total-coloring-maxdeg5-dead-ends (radius-1 decide fails for Delta=3; Kempe needs <=2 swaps).

## Leg 1: gemini  (08:46, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 70, sorries 1, lines 2506 (was 27 / 1 / 934)
# notes_gemini: TotalColoring maxDegree_le_five (relay leg 1, gemini)

## Approach and Progress in Leg 1
1. Kept every existing compiled lemma in `OMATC` (`Good`, `totalColorable_of_good`, `tcn_le`, `case_zero`, `case_one`, `fin2`, `step2`, `case_two`, `pick_edge`, `stepD`, `reduce_to_core`, `swapC*`, `kempe_swap`, `kempe_component`, `core_three_closed`, `case_high`).
2. **Proved Delta = 3 completely** by integrating merged upstream `namespace OMA.TotalC3` from `proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H1.lean` (@koolkao, PR #8576, with CREDIT header). Narrowed `OMATC.core_colorable` and `OMATC.case_high` from `3 <= G.maxDegree <= 5` to `4 <= G.maxDegree <= 5`.
3. **Proved `R1.H2.R1.H3.R1.H1` completely from scratch (0 sorries)** in `namespace OMATC_H1` (also saved standalone in `.oma/scratch/h1_rows.lean`):
   - Compiled lemmas: `OMATC_H1.row`, `eq_zero_of_sum_le_two_two`, `eq_zero_of_sum_le_two_val_two`, `eq_zero_of_sum_eq_one`, `exists_pos_of_sum_pos`, `exists_ne_pos_of_sum_eq_two`, `IsPath`, `exists_max_path`, `internal_eq_zero`, `row_path_eq`, `row_cycle_eq`, `decomp_aux`, `H1_proved`.
   - `OMATC_H1.H1_proved` matches the exact type of `OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_maxDegree_le_five_R1_H2_R1_H3_R1.H1`: every finite loopless multigraph of max degree <= 2 decomposes into vertex-disjoint paths, cycles, and doubled edges (2-cycles).
4. Verified `proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.lean` (111 KiB, 2506 lines, 0 double quotes): compiles cleanly in ~20s via `lake env lean` with 1 sorry (`OMATC.core_colorable`, `4 <= G.maxDegree <= 5`), and `tools/lint.py` reports only `forbidden: 'sorry'`.

## Exact Remaining Gap & Strategy for Leg 2
The merged upstream repo ALREADY contains complete proofs of:
- Delta = 4: `proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1.lean` (@sobrien032; 246 KiB raw, 221 KiB comment-stripped; 0 double quotes). Proves `TotalFive.six_colors_of_degree_le_four`.
- Delta = 5 reduction to 5-regular matched multigraph: `proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H2.lean` (@sobrien032; 192 KiB raw, 171 KiB comment-stripped; **contains double quotes in comments — must strip!**). Proves `MultFive.simple_of_regular_matching`.

**IMPORTANT FILE SIZE BUDGET (512 KiB hard cap in `tools/lint.py`)**:
- `R1.H1` (37 KiB stripped) + `R1.H2.R1.H1` (221 KiB stripped) + `R1.H2.R1.H2` (171 KiB stripped) = **429 KiB**, leaving **83 KiB** for `OMATC_H1` (~15 KiB) + `H2` + `H3` + `OMATC`!
- Keep `OMATC` lemmas only while developing, OR keep stripped versions under 512 KiB (or check if `R1.H2.R1.H1` and `R1.H2.R1.H2` share/have unused sections like `FiveRegularCut` to reclaim space). Do NOT paste raw `R1.H2.R1.H1` + `R1.H2.R1.H2` before solving `H2` and `H3`, because 11,000 lines slows edit-compile cycles.

**Sole unproved mathematics (develop in `.oma/scratch/` first)**:
From `reductions/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H3.R1.lean`:
1. **`H2` (folded 3-color palette)**: Given `U`, max-deg <= 2 simple graphs `S, F`, and `t : U -> Bool` with tt-edges of `F` inside `S`, no 3-vertex `t=true` path in `F`, and no 6-vertex square obstruction (`S`-4-cycle of `t=true` with `F`-matching + two `t=false` common neighbors `x, y`), construct `c : U -> Fin 3` (proper on `S`), `h : F.edgeSet -> Fin 3` (proper on `F`), with `t v = true -> v in e -> h e != c v`.
   - Minimal counterexample reductions already verified mathematically:
     - (R1) Delete `S`-edges incident to `t=false` vertices (recolor `c v` avoiding <=2 `S`-neighbors).
     - (R2) Delete `F`-edges between two `t=false` vertices (color `h e` avoiding <=2 adjacent `F`-edges).
     - (R3) Every `t=false` vertex has `d_F = 2` with both `F`-neighbors `t=true`.
     - (R4) Every `t=true` vertex has `d_F >= 1`; if `d_F = 1`, its `F`-neighbor is `t=true` with `d_S(v) = 2` and `d_F(u) = 2`.
     - Components of `F` without tt-edges are ALWAYS colorable for ANY proper 3-coloring `c` of `S` (odd cycle cannot be edge-covered by an independent set of `t=true` vertices, leaving a 3-list edge).
2. **`H3` (Kostochka 1996 Sections 4-5 transfer)**: Given a 5-regular loopless multigraph `(W, A, mult)` with a perfect matching `M`, decompose `G - M` (4-regular) into two 2-factors `H1, H2` (using Eulerian orientation + Hall/Konig 2-regular bipartite split), use `OMATC_H1.H1_proved` to decompose into cycles, color `M`, one 2-factor, and a chosen subset `V1` with 4 colors `{3,4,5,6}`, build `(S, F, t)` on folded vertices `Sym2 W` for the remaining 3 colors `{0,1,2}`, avoid the square obstruction, and invoke `H2`.

## Dead Ends
- Same as `HANDOVER_NOTES.md`: radius-1 local recoloring fails for Delta >= 3; `lem2` cycle list-coloring fails for q >= 5.
- Do NOT paste raw `R1.H2.R1.H2.lean` without stripping double quotes from comments (violates no-double-quote rule) and do not exceed 512 KiB total file size.
