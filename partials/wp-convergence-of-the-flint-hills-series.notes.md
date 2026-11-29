# Relay notes for wp-convergence-of-the-flint-hills-series (prize: )


## Leg 2: fable  (23:28, 5 min, ended: exit)
File stats: proved lemmas 46, sorries 1, lines 1023 (was 0 / 1 / 10)
# notes_fable: wp-convergence-of-the-flint-hills-series (leg 2, fable, 28 Nov 23:22-23:3x)

## Approach
Target = the open Flint Hills problem. Statement is the FC target FlintCooksonHills.flint_hills_series_converges
after unfolding flintHillsSeries (same summand, index n+1). So I ported our checker-accepted R2 tree
(runs/FlintCooksonHills.flint_hills_series_converges-relay2-2132/final_reduction.lean, PR 59644) into the proof file.

## What compiled (direct compile: cd repo/.oma/formal-conjectures && lake env lean <abs path>; 12 s, 0 errors, 1 sorry warning)
File = 1024 lines, namespace OMA.FlintWP. All of these are proved:
- defs H1, H2 (the two determinant leaves, verbatim from R2)
- OAI.PiExponent parameter lemmas (exists_rational_parameters, exists_eta_preserving_exponent_gap,
  exists_small_rational_sigma, dimension_* lemmas, exists_dimension_margin, exists_initial_scale)
- params, select, excl (H1 -> H2 -> finite exclusion), pi_exp (exclusion -> exponent bound for pi)
- OMA.FCH.sep/blk/floor_close/floor_bound, dyadic (spacing bound -> summable 1/(q^3 dist^2))
- dist_mul_pos .. uniform_dist_lower_bound, grp_* lemmas, abs_sin_lower_dist, flint_term_le_dist_term,
  summable_grp_comp, flint_of_dist_summable, flint_of_H1_H2
- flint_wp (FC form of the series) and OMA.solution (rw to flintHillsSeries, then exact)

## Exact remaining gap (ONE sorry)
theorem core : H1 /\ H2  (line ~1008)
H1 = truncated logarithmic interpolation matrix has full row rank at cofinally many H (geometry / zero estimate);
H2 = rows become dependent for all large H when every p_i/q_i is a q_i^(-nu) approximation of pi (arithmetic + analysis).
These two are the heart of OpenAI, The irrationality exponent of pi is 2. Lean source exists locally:
/workspace/left-to-solve/ext/openai-math/lean/OAI/NumberTheory/PiExponent (869 files, 94948 lines, toolchain v4.34.1,
other Mathlib rev; ours is v4.33.1). Not portable inside a relay leg. No other route: convergence needs mu(pi) < 5/2,
best classical bound is 7.1.

## Dead ends / pitfalls
- Direct port of openai/math PiExponent into one file: far too large, different toolchain.
- The R2 file embeds the Apache license text, which contains double-quote characters (forbidden in proofs/): stripped,
  replaced by a short CREDIT header (source, commit, path, Apache-2.0).
- Do not write the forbidden word in comments (the lint and the driver count it textually).
- Lint verdict on this file: only error is the forbidden placeholder; format/import/OMA.solution line are fine.

## Checker status (23:27)
- tools/lint.py on the file: ok=false, single error = the forbidden placeholder (import line, OMA.solution line, no double quotes all fine).
- oma_check.sh went to the remote PC (picked up after 15 s); I cut the wait at 110 s, so no remote verdict was read. It can only be the lint rejection above.
- Sorry count: 1 at leg start (bare skeleton), 1 at leg end (core), with about 45 compiled declarations in between.

## Next leg
Nothing short of H1 and H2 closes the file. Do not retry the port of openai/math in a 20-minute leg. If a leg has hours:
start from ext/openai-math/lean/OAI/NumberTheory/PiExponent/Main.lean and map its top-level theorems onto H1 (full rank) and H2 (rank loss).
