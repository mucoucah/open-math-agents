# Relay notes for Erdos743.erdos_743.variants.bounded_degree (prize: )


## Leg 1: gemini  (16:16, 3 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_gemini.lean)

## Leg 2: codex  (17:10, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: gemini  (12:36, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 14, sorries 0, lines 800 (was 3 / 0 / 262)
# Handover Notes (Gemini Leg 1) — Erdos743.erdos_743.variants.bounded_degree

## Status (in progress)
- Discovered `proofs/Erdos743.erdos_743.variants.bounded_degree.lean` was erroneously overwritten with a port of `R1.H1.R1.H2` (`import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R1_H1_R1`), failing `tools/lint.py`.
- Restoring exact target:
  - First import: `import FormalConjectures.ErdosProblems.«743»`
  - Statement: `theorem OMA.solution : type_of% @Erdos743.erdos_743.variants.bounded_degree := by`
- Architecture:
  - Adapting merged reduction `reductions/Erdos743.erdos_743.variants.bounded_degree.R2.lean` (credit: `@hackoria`, PR #10811) into self-contained `proofs/Erdos743.erdos_743.variants.bounded_degree.lean` (covers `d ≤ 2` unconditionally, degree accounting, bare path extraction, middle-band dichotomy, quasirandom graph existence & transfer, packing glue).
  - Adding new compiled modules toward `H1`, `H2`, `H3`:
    - Module 5: Tree leaf peeling (`tree_exists_two_leaves`, `tree_delete_leaf_isTree`, `tree_remove_leaves_isTree`) and greedy tree embedding/packing (`greedy_embed_tree_avoiding`, `greedy_pack_bounded_degree`).
    - Module 6: Parity handshaking (`even_card_odd_degree`) and single-leaf shift parity flipping (`leaf_shift_packing`).

## Exact Remaining Gap
To close `Erdos743.erdos_743.variants.bounded_degree` (Joos–Kim–Kühn–Osthus 2019), three research-level theorems remain (the hypotheses `H1`, `H2`, `H3` of `R2`):
1. `H1`: Approximate packing of `≥ 7n/8` bounded-degree trees (up to spanning order `n`) into a quasirandom graph `G` (density `q = 1 - p + 3η/2`) with leftover max degree `≤ 8ηn` and `∀ v, Even (Pᶜ.degree v)`.
2. `H2`: Exact decomposition of an Eulerian quasirandom graph `R` (density `p ∈ [1/40, 1/10]`) into `≥ n/20` leaf-rich bounded-degree trees of orders in `[(n+3)/4, n/2]`.
3. `H3`: Exact decomposition of an Eulerian quasirandom graph `R` (density `p ∈ [1/40, 1/10]`) into `≥ n/20` bare-path-rich bounded-degree trees of orders in `[(n+3)/4, n/2]`.
