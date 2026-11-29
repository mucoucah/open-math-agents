# Relay notes for DeGiorgi.DeGiorgi_eight (prize: )


## Leg 2: fable  (17:40, 13 min, ended: exit)
File stats: proved lemmas 14, sorries 2, lines 320 (was 1 / 0 / 48)
# notes_fable: DeGiorgi.DeGiorgi_eight (relay leg 2, fable, 28 Nov 17:27-17:46)

## Status
Target = De Giorgi conjecture in dimension 8 (bounded monotone Allen-Cahn solutions have hyperplane level sets).
Faithful formalization of an OPEN problem (only an unverified OpenAI manuscript claims it; no Lean anywhere locally,
no local copy of openai/math, no network). No loophole seen: DeGiorgi_two / three needed 1000+ line real proofs
with the same definitions. RESULT: STALLED (2 sorries, both deep).

## Approach (file proofs/DeGiorgi.DeGiorgi_eight.lean, 17:38 version, compiled with direct lake env lean, 70 s)
The file was the merged reduction R1 (theorem main : H1 -> H2 -> target, no OMA.solution at all).
Rewritten as a real proofs file with theorem OMA.solution. Exactly TWO sorries, both in namespace DG8Aux:
- sup_value: for a bounded solution u with positive e0-derivative and every x,
  iSup over t of u (x + t e0) = 1.  This is HALF of R1.H2 (the open core); the other half is now proved.
- savin_eight_quotients: R1.H1 (Savin 2009, dim 8) in classical 1D-symmetry form: given the two limits,
  exists c : Fin 8 -> R with fderiv u x (single i 1) = c i * fderiv u x (single 0 1) for all x, i.

## Compiled lemmas (no sorry), all in namespace DG8Aux
- strictMono_line (adapted from Robert Beathard, ge_nine.R1.H1.R1), bddAbove_line, bddBelow_line
- tendsto_line_atTop / tendsto_line_atBot: limits along e0 exist and equal ciSup / ciInf
- negCLM (def), negCLM_apply, laplacian_comp_neg: Laplacian (u o neg) x = Laplacian u (-x)
  (technique of laplacian_comp_proj by Lettucrisp, ge_nine.R1.H2: ContinuousLinearMap.iteratedFDeriv_comp_right)
- reflect_solution, reflect_pos: -(u o negCLM) is again a bounded solution with positive e0-derivative
- limit_atTop (from sup_value), limit_atBot (limit_atTop applied to the reflected solution at -x)
- hyperplanes_of_constant_quotient (dim 8 port of Elnasri three.R1 / dk8827 two.R1)
- savin_eight (R1.H1 form, from savin_eight_quotients)
- OMA.solution glue: savin_eight + limit_atTop + limit_atBot

## Exact remaining gap
1. sup_value (open mathematics for n = 8: the monotone limit at +infinity is the constant 1).
   Natural next sub-steps (none done): |u| <= 1 (maximum principle; see weak_maximum / gaussian_minorant in
   reductions/DeGiorgi.DeGiorgi_ge_nine.R2.lean by huurou), limit is a stable solution on R^7.
2. savin_eight_quotients (Savin, Annals 169; long regularity proof, nothing of it in Mathlib).

## Dead ends / do not repeat
- oma_check.sh rejects any file containing sorry at lint; compile partials with
  cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path>
- Energy/Liouville route of dims 2,3 (Ambrosio-Cabre, energy O(R^2)) does not extend to dim 8; do not port it.
- Scratch copies: .oma/scratch/dg8_work.lean (earlier), .oma/scratch/dg8_work2.lean (= current proofs file).

## Final state (17:40)
- proofs file recompiled after adding the Lettucrisp credit line: no errors, 2 sorries (sup_value, savin_eight_quotients).
- oma_check.sh verdict: rejected, reason lint: forbidden: 'sorry' (file shape, import, target and theorem name all recognised).
- RESULT: STALLED. Blockers: sup_value (open core, one-sided) and savin_eight_quotients (Savin 2009).
