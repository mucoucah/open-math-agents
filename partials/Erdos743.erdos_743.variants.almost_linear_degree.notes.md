# Relay notes for Erdos743.erdos_743.variants.almost_linear_degree (prize: )


## Leg 2: codex  (16:14, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 2: codex  (17:10, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: gemini  (20:19, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_gemini.lean)

## Leg 1: gemini  (13:17, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 28, sorries 2, lines 1795 (was 7 / 0 / 613)
# Gemini Leg 1 Notes — Erdos743.erdos_743.variants.almost_linear_degree

## Approach
The starting file contains VestigeClub's compiled R2 reduction (`OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2`), which reduces `Erdos743.erdos_743.variants.almost_linear_degree` to two hypotheses (following Allen–Böttcher–Clemens–Hladký–Piguet–Taraz, arXiv:2106.11720v3):
- `H1`: Perfect packing when `J ⊆ Icc ((n+3)/4) (n/2)` has total leaf count `≥ n^2 / 4000000` (Theorem 5).
- `H2`: Perfect packing when `J ⊆ Icc ((n+3)/4) (n/2)` (`|J| = n/1000`) has `n/1000` vertex-disjoint 12-vertex bare paths per tree and disjoint `K ⊆ Icc 3 (3*n/4)` (`4*n ≤ 3*(2*K.card)`) has an independent leaf pair per tree (Theorem 10).

In Leg 1, we keep all compiled lemmas from R2 intact, add `theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.almost_linear_degree`, and build & verify core reusable building blocks for `H1` and `H2`:
1. Leaf-trimming & packing extension (`no_adj_leaves_of_three_le`, `trim_leaves_isTree`, `leaf_unique_parent_in_compl`, `select_leaf_budget`, `extend_packing_with_leaves`).
2. Hakimi exact orientation theorem via Hall's Marriage Theorem (`exists_orientation_with_outdegrees`), quasirandom subset edge bound via Cauchy–Schwarz (`quasirandom_subset_edges_bound`), and quasirandom orientation theorem (`exists_orientation_of_quasirandom`).
3. Parity-fixing primitives for `H2` (`even_card_odd_degree`, `leaf_switch_parity`).

## Compiled Lemmas (in progress)
- From R2: `tree_degree_accounting`, `tree_extract_bare_paths`, `independent_leaf_pair`, `odd_reservoir`, `leaf_mass`, `two_le_tree_maxDegree`, `main`.
- New lemmas being added and verified now.

## Exact Remaining Gap
- Randomized greedy almost-packing of trees with `maxDegree ≤ c n / log n` into a quasirandom host `K_n \ R` (nibble / martingale concentration).
- Rainbow/conflict-free leaf assignment inside an oriented quasirandom leftover graph `H = R ∪ L` (finishing `H1`).
- Parity-fixing sequence using `K` + bare-path absorption of Eulerian sparse leftover into `J` (finishing `H2`).

## Dead Ends
- None yet.
