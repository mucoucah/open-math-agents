# Relay notes for erdos-475 (prize: )


## Leg 2: fable  (12:50, 60 min, ended: max60)
File stats: proved lemmas 57, sorries 1, lines 1303 (was 0 / 1 / 9)
# erdos-475 notes (fable leg 2, 29 Nov 2026)

## Plan (manager)
Target = Graham rearrangement conjecture for ALL primes p and all A in F_p minus 0. Faithful statement,
loophole audit negative (Nodup + toFinset = A + distinct nonempty initial-segment sums). Open in general
(known: card <= 12, card >= p-3, p large). So: partial with ONE open lemma OMA.E475.core_open.
Decomposition (namespace OMA.E475, parts in .oma/scratch/e475/*.lean, assemble.sh builds the proof file):
1. head.lean (DONE, compiled): StrongValid (all initial sums incl. empty distinct), valid_cons
   (x :: strongly valid = valid), strongValid_of_valid_cons, sol_of_perm, sol_of_list.
2. large.lean (prover A): geom_take_sum, valid_geometric, nodup_geometric, exists_primitive,
   sol_large (p - 2 <= card): list x, xg, ..., x g^(t-1) along a primitive root g.
3. small.lean (prover B): strongValid_one..four (explicit lists), exists_strong_three, sol_small (card <= 4).
4. five.lean (prover C, stretch): exists_strong_four (Alspach k=4 by matching casework), sol_five.
5. tail.lean: core_open (sorry, hypotheses tightened as parts land) + main_all glue + OMA.solution.

## Workflow
- Problem imports OMAStatements.S_erdos_475 (no local olean): compile inline with
  .oma/scratch/e475/build.sh ALL (statement text + proof body), about 20 s. build.sh PART compiles head + part.
- CHECK_REMOTE=pc: do not call oma_check.sh on a file with sorry (lint rejects, may block for minutes).
- Lint bans the standalone words: partial, prefix, meta, attribute, notation, macro, syntax, elab*, IO. No double quotes.

## State (12:48, final shape)
- proofs/erdos-475.lean compiles inline (.oma/scratch/e475/build.sh ALL, 25 s), 1303 lines, 59 declarations,
  ONE sorry: OMA.E475.core_open (7 <= A.card, A.card + 3 <= p, 1 in A, 11 <= p). Lint clean except the sorry.
  Backup of the landed file: .oma/scratch/e475/erdos-475_landed_final.lean
- PROVED and landed (all in namespace OMA.E475):
  head: StrongValid, valid_cons, strongValid_of_valid_cons, sol_of_perm, sol_of_list.
  large.lean: geom_take_sum, pow_inj_aux, valid_geometric, nodup_geometric, exists_primitive,
    sol_large (p - 2 <= card, any p): list x, xg, .., x g^(t-1) along a primitive root g.
  small.lean: strongValid_nil/one/two/three/four, exists_strong_three, exists_strong_four(_aux),
    perm_of_nodup_mem, nodup4, sol_small (card <= 5).
  six.lean: strongValid_cons, strongValid_five.
  six_a.lean: strong_five_noU_Z, strong_five_noU_noZ, strong_five_noU.
  six_b.lean: strong_five_U_Z, strong_five_U_T, strong_five_U_none, strong_five_U_noZ, strong_five_U.
  six_c.lean: exists_strong_five (Alspach k=5: 5 distinct nonzero elements with nonzero total have an
    ordering with all initial sums distinct and nonzero), sol_six (card = 6).
  extras4.lean: strong_of_perm, strong_sol_small (strong form for every set of at most 5 nonzero
    residues with nonzero total, Finset statement).
  extras.lean: take_map_mul_sum, valid_map_mul, strongValid_map_mul, sol_scale (dilation symmetry),
    sol_iff_strong (target for nonempty A iff some x in A with a strongly valid ordering of A.erase x).
  extras5.lean: sol_of_strong_pred (strong form for all subsets one smaller with nonzero total
    implies the target for A; general card >= 2).
  extras3.lean: take_val_sum_lt_aux, take_val_sum_cast, take_val_sum_le, valid_of_val_sum_lt,
    sol_of_val_sum_lt, sol_of_dilate_val_sum_lt (rectifiable sets: a dilate with sum of vals < p).
  extras2.lean: sol_geometric, sol_prime_lt_eleven (all primes p < 11 done).
  extras6.lean: strongValid_geometric, sol_geometric_insert (geometric progression plus one arbitrary
    element; covers card = p - 3 when the ratio of the two missing elements is g or g^2, g primitive).
  extras7.lean: sol_missing_pair_sq (card = p - 3 with missing residues u and u g^2, g primitive).
  extras8.lean: sol_missing_pair (card = p - 3 with missing residues u and u g, g primitive).
  extras9.lean: sol_card_le_six (card <= 6 in one statement).
  extras10.lean: sol_of_card (card <= 6 or p - 2 <= card, one statement).
  tail.lean: core_open (sorry), main_all glue (card <= 5, card = 6, p - 2 <= card, else dilate by
    the inverse of an element and call core_open), OMA.solution.
- Method for k=5: atoms Z(u,v): u+v=0, T(u,v): u+v=S, U(u): u=S; explicit lists per case, every
  linear side condition closed by grind (works well on ZMod p), relabeled helper calls.
- Rebuild the proof file:
  .oma/scratch/e475/assemble.sh large small six six_a six_b six_c extras4 extras extras5 extras3 extras2 extras6 extras7 extras8 extras9 extras10
- Provers (Opus) finished each part in 1 to 5 minutes when given the exact case table.

## Remaining gap
- core_open: 7 <= card <= p - 3, p >= 11, 1 in A. This is the open Graham conjecture range; known
  results (card <= 12 Costa-Pellegrini by Nullstellensatz + computer; card = p - 3 HOS19 explicit
  constructions; large p by four papers) are not formalized. Next concrete steps if someone continues:
  (1) card = 7 needs the strong form for 6 elements (atoms: zero pairs, zero triples, pairs summing
  to S, elements equal to S; zero triples form a linear space on 6 points): same method, larger table.
  (2) card = p - 3: A = all nonzero minus u, v; geometric ordering works only when v/u or u/v is a
  primitive root (sol_geometric); the general case needs the HOS19 constructions.

## Dead ends
- strongValid_five by interval_cases + first over 30 linear_combination alternatives: heartbeat timeout;
  use strongValid_cons instead (done).
- card = p - 3 (HOS19) and Kravitz rectification (needs the integer ordering lemma; the naive
  positives-then-negatives or alternate-sign greedy orderings fail on {1,2,3,-1,-2,-3}): not attempted.
- Do not call oma_check.sh while the sorry remains (CHECK_REMOTE=pc, lint rejects, can block minutes).
