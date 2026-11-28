# Relay notes for Green46.green_46.variants.lower (prize: )


## Leg 1: gemini  (17:14, 3 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_gemini.lean)

## Leg 1: gemini  (13:53, 20 min, ended: cap20_sorry_unchanged)
File stats: proved lemmas 1, sorries 0, lines 74 (was 1 / 0 / 74)
# Handover notes — Green46.green_46.variants.lower (Gemini leg 1)

## Status & Critical Findings
1. **Current file `proofs/Green46.green_46.variants.lower.lean` was mis-seeded**: it had `import OMAReductions.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1` and proved `OMA.R_Green46_green_46_variants_lower_R1_H1_R1_H1_R1.H2` instead of `type_of% @Green46.green_46.variants.lower`, failing `tools/lint.py`.
2. **Existing merged reduction tree in `wt10`** (already 10/12 leaves proved, 350 KB total):
   - `R1` (`chris01-dev`) reduces `Green46.green_46.variants.lower` to `R1.H1` (FGKMT Thm 2) and `R1.H2` (smooth numbers, proved by `PanPapag`).
   - `R1.H1.R1` (`ZedingZhang`) reduces `R1.H1` to `R1.H1.R1.H1` (small-prime sieve + edge laws) and `R1.H1.R1.H2` (finite hypergraph rounding).
   - `R1.H1.R1.H1.R1` (`marcusbuffett`) + `H2`, `H3` (`ivillar`) + `R1.H1.R1.H1.R1.H1.R1` (`physbuzz`) + `H1` (`Abubakar2105`, 200 KB PNT + Mertens) reduce `R1.H1.R1.H1` to ONE remaining leaf:
     - **Missing Leaf A**: `R1.H1.R1.H1.R1.H1.R1.H2` (FGKMT Theorem 5: Maynard-Tao sieve weights + Bombieri-Vinogradov shift laws on typical small-prime sieves).
   - `R1.H1.R1.H2.R1` (`Abubakar2105`) + `H2` (`PanPapag`, Hoeffding random partition) reduce `R1.H1.R1.H2` to ONE remaining leaf:
     - **Missing Leaf B**: `R1.H1.R1.H2.R1.H1` (FGKMT Theorem 3: probabilistic hypergraph covering / Rodl nibble).
3. **File size / architecture constraint for `proofs/Green46.green_46.variants.lower.lean`**:
   - `tools/lint.py` caps `proofs/Green46.green_46.variants.lower.lean` at 512 KiB and forbids `OMAReductions` imports.
   - Existing proved tree is 350 KB; Bombieri-Vinogradov in `proofs/ElliottHalberstamConjecture.*` is 877 KB alone. Thus a self-contained single-file proof of `Green46.green_46.variants.lower` faces both the 512 KiB size cap (would need `tools/large_proofs.txt` or closing the two missing step files in the reduction tree) and the two unproved major theorems (Leaf A & Leaf B).

## Current Plan (Leg 1)
- Repair `proofs/Green46.green_46.variants.lower.lean` so it targets `type_of% @Green46.green_46.variants.lower` with `import FormalConjectures.GreensOpenProblems.«46»`.
- Develop and compile a clean finite-probability proof of **Missing Leaf B** (FGKMT Theorem 3, `R1.H1.R1.H2.R1.H1`) in `.oma/scratch/fgkmt_thm3.lean` and integrate compiled lemmas into `proofs/Green46.green_46.variants.lower.lean`.

## Compiled Lemmas
- (in progress)

## Exact Remaining Gap
- Missing Leaf B (`R1.H1.R1.H2.R1.H1`, FGKMT Theorem 3) — actively proving now.
- Missing Leaf A (`R1.H1.R1.H1.R1.H1.R1.H2`, FGKMT Theorem 5: Maynard-Tao sieve + Bombieri-Vinogradov) — requires BV + Maynard-Tao + FGKMT Section 6-7.
