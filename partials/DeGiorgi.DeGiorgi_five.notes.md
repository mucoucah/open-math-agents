# Relay notes for DeGiorgi.DeGiorgi_five (prize: )


## Leg 1: gemini  (19:12, 60 min, ended: max60)
File stats: proved lemmas 99, sorries 2, lines 4004 (was 0 / 1 / 10)
# Relay notes (Gemini leg 1) for DeGiorgi.DeGiorgi_five

## Status (compiled cleanly, 0 errors, 0 non-sorry warnings, 2 isolated sorries)
Target: `DeGiorgi.DeGiorgi_five` (`DeGiorgi_conclusion 5`), faithful formalization of the open De Giorgi conjecture in dimension 5 (no Lean proof in local `openai/math`; OpenAI family 375 manuscript is an unrefereed Sep 2026 PDF not present locally and without Lean formalization).
File: `proofs/DeGiorgi.DeGiorgi_five.lean` (4004 lines, zero double quotes, verified with `lake env lean`).

## Compiled lemmas (verified with Lean v4.33.1, zero errors, zero non-sorry warnings)
All in namespace `DG5Aux` in `proofs/DeGiorgi.DeGiorgi_five.lean`:
- Section 1 (monotonicity & limits): `strictMono_line`, `bddAbove_line`, `bddBelow_line`, `tendsto_line_atTop`, `tendsto_line_atBot`, `iSup_line_shift`, `iInf_line_shift`
- Section 2 (trace, reflection, weak maximum principle): `trace_lines`, `negCLM`, `negCLM_apply`, `laplacian_comp_neg`, `laplacian_neg_fun`, `laplacian_const_sub`, `reflect_solution`, `reflect_pos`, `laplacian_min`, `radial_laplacian`, `weak_maximum`
- Section 3 (sharp pointwise bounds): `le_one_of_isBoundedSolution`, `abs_le_one_of_isBoundedSolution`, `abs_lt_one_of_posDeriv`, `sup_bounds`, `inf_bounds`
- Section 4 (global gradient bound on R^5): `global_fderiv_bound` (`‖fderiv ℝ u x‖ ≤ 12`), `global_partial_bound`, `global_lipschitz`
- Section 5 (weak PDE, quotient equation, stability): `partialDerivative`, `weak_partial`, `quotient_weak_eq`, `stability_ineq`
- Section 6 (hyperplanes): `hyperplanes_of_constant_quotient`
- Section 6b (limit profile `uPlus`): `uPlus`, `uPlus_lipschitz`, `uPlus_continuous`, `laplacian_comp_add`, `shift_solution`, `shift_pos`, `uPlus_weak_solution`, `uPlus_stability`, `integral_partial_eq_zero`, `integral_laplacian_eq_zero`, `sup_value_of_uPlus_const`
- Section 6c (Alberti-Ambrosio-Cabre 2001 calibration, minimality, energy growth): `energyDensity`, `calibration_energy_identity`, `calibration_minimizer_shift`, `exists_shift_of_lt_one`, `global_minimizer`, `energy_growth_bound` (`∫_{B_R} energyDensity u ≤ C * R^4` for all `R ≥ 1`)
- Section 6d (NEW in this leg):
  - Unconditional Alberti-Ambrosio-Cabre minimality between `uMinus` and `uPlus` (NO `hlim` hypothesis): `uMinus_lipschitz`, `uMinus_continuous`, `exists_shift_between_limits`, `minimizer_between_limits`
  - Weighted Caccioppoli inequality & subquadratic gradient-energy Liouville theorem in R^5: `quotient_caccioppoli`, `quotient_caccioppoli_ball`, `hyperplanes_of_subquadratic_grad_energy`
  - Exact Allen-Cahn stress-energy tensor conservation, inner-variation identity, Pohozaev radial identity, and 5D ball monotonicity formula (under Modica's inequality): `energyDensity_contDiff`, `energyDensity_partial`, `stressEnergy`, `stress_energy_div_zero`, `inner_variation_identity`, `pohozaev_radial_identity`, `allen_cahn_monotonicity_of_modica`
- Section 7 (assembly): `sup_value`, `limit_atTop`, `limit_atBot`, `savin_five`, `OMA.solution`

## Exact remaining gaps (2 isolated sorries)
1. `uPlus_const` (line 3950): For every bounded classical solution of `Delta u + u - u^3 = 0` on `R^5` with `partial_0 u > 0`, the limit profile `uPlus u` (already proved 12-Lipschitz, `e0`-invariant, weak solution, stable on `R^5`, and `u` is unconditionally minimizing between `uMinus` and `uPlus`) is constant. This is the genuine open mathematical core of De Giorgi's conjecture in dimension 5 (even for `n = 4`, removing Savin's asymptotic limit hypothesis `lim_{x_0 -> +-infty} u = +-1` is an open problem in refereed mathematics).
2. `savin_five_quotients` (line 3979): Savin's 2009 theorem (Annals of Math. 169, 41-78) in dimension 5. Under `hlim`, we now have `global_minimizer`, `energy_growth_bound` (`O(R^4)`), `stress_energy_div_zero`, `pohozaev_radial_identity`, and `allen_cahn_monotonicity_of_modica`. Remaining pieces needed for Savin (2009) are:
   - Pointwise Modica inequality `1/2 * ‖∇ u‖^2 ≤ 1/4 * (1 - u^2)^2` (requires C^3 bootstrap / elliptic regularity from C^2 `ContDiff ℝ 2 u` before applying the maximum principle to `P = 1/2 |∇ u|^2 - W(u)`),
   - Modica-Mortola Gamma-convergence of rescaled Allen-Cahn energies to BV perimeter + compactness of blow-down limits,
   - Simons-Bernstein regularity of minimizing perimeter cones in `R^5` (`n ≤ 7`),
   - Savin's viscosity Harnack inequality and flatness improvement theorem.

## Dead ends / Pitfalls to avoid
- Do NOT try to close `DeGiorgi_five` via the Ambrosio-Cabre Caccioppoli-Liouville argument alone: `hyperplanes_of_subquadratic_grad_energy` requires `o(R^2)` gradient energy on annuli, whereas 5D phase transitions have optimal `Theta(R^4)` energy (`energy_growth_bound`).
- Do NOT differentiate `P = 1/2 |∇ u|^2 - W(u)` directly with `ContDiff ℝ 2 u`: computing `Delta P` requires at least `C^3` regularity (Newtonian potential / Schauder bootstrap not yet in Mathlib).
- `DeGiorgi.DeGiorgi_five` has no misformalization (`Δ` is standard `+∑ ∂_{ii}`, `HasPositiveDeriv` is `∂_0 u > 0`, `HasHyperplaneLevelSets` is `finrank = 4`).
- `oma_check.sh` rejects immediately at lint stage when any `sorry` is present; use `cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean /workspace/left-to-solve/wt11/proofs/DeGiorgi.DeGiorgi_five.lean` for local verification while sorries remain.
