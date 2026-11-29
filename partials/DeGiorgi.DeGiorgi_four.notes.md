# Relay notes for DeGiorgi.DeGiorgi_four (prize: )


## Leg 2: fable  (18:44, 5 min, ended: exit)
File stats: proved lemmas 11, sorries 1, lines 225 (was 0 / 1 / 10)
# notes_fable: DeGiorgi.DeGiorgi_four (relay leg 2, fable, 28 Nov 18:38-18:45)

## Status
Target = De Giorgi conjecture in dimension 4. Faithful formalization of an OPEN problem (dims 4..8 open in the
literature; only the unverified OpenAI manuscript, openai/math family 375, claims dim 8 and hence dims <= 8).
RESULT: STALLED with ONE sorry. File compiles by direct lake env lean in 9 s (one sorry warning, no errors).

## Approach (proofs/DeGiorgi.DeGiorgi_four.lean, 225 lines; copy in .oma/scratch/dg4_work.lean)
Cylindrical dimension lifting: if u solves the problem on R^m then u o proj solves it on R^(m+1), and a
hyperplane level set upstairs pulls back to a hyperplane level set downstairs. So dim 8 implies dim 4.
- was: theorem OMA.solution := by sorry (nothing else).
- now: OMA.solution := DG4Aux.dg_four, proved from the single open leaf DG4Aux.dg_eight.

## Compiled lemmas (no sorry), namespace DG4Aux
- projCLM, embCLM (defs), proj_emb, proj_single_castSucc, proj_single_last, proj_single_zero,
  laplacian_comp_proj  (all adapted from Lettucrisp, merged proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean; CREDIT header in file)
- lift_step (m) [NeZero m] : DeGiorgi_conclusion (m + 1) -> DeGiorgi_conclusion m   (general m, reusable for five/six/seven)
- dg_seven, dg_six, dg_five, dg_four : each is lift_step applied to the previous one
- OMA.solution := dg_four

## Exact remaining gap (the ONLY sorry)
- DG4Aux.dg_eight : DeGiorgi.DeGiorgi_conclusion 8   (= site target DeGiorgi.DeGiorgi_eight, open).
  Any proof of the conclusion in dimension 5, 6, 7 or 8 closes the file via lift_step.
  Our dim-8 partial (wt10 proofs/DeGiorgi.DeGiorgi_eight.lean, 2 sorries sup_value + savin_eight_quotients)
  plugs straight into dg_eight if a finer leaf structure is wanted (that would make 2 sorries here, so not done).

## Useful facts found this leg
- There IS a local copy of openai/math at /workspace/left-to-solve/ext/openai-math (commit 3344da5).
  Manuscript: preprints/De-Giorgis-conjecture-in-dimension-eight-September-26-2026/article.pdf.
  Lean: lean/OAI/Analysis/AllenCahn/ (53 files, 14k lines, namespace OAI.DeGiorgi) is only PARTIAL:
  it defines MonotoneRigidityEight / StableRigiditySeven as Props (never proved) and proves side pieces
  (classified_or_positive_defect, classified_of_zero_defect, stable_of_coordinate_monotone,
  monotone_line_end_limits, Modica-type estimates). No docs/375.md. It does NOT give dg_eight.
- A reduction file for four is immediate from lift_step: main : H1 -> target with H1 := DeGiorgi_conclusion 8
  (or the weaker DeGiorgi_conclusion 5).

## Dead ends / do not repeat
- oma_check.sh rejects any file containing sorry at lint; compile partials with
  cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path>
- Dim 4 has no elementary shortcut: the limits at +-infinity are stable solutions on R^3, whose classification
  is itself open; the energy/Liouville route of dims 2,3 (Ambrosio-Cabre) stops at dim 3.
- Do not split dg_eight into the two dim-8 leaves inside this file unless one of them can be closed
  (it only raises the sorry count).

## Final state (18:43)
- oma_check.sh verdict: rejected, reason lint: forbidden: 'sorry' (file shape, import, target, theorem name all recognised).
- Direct lake env lean: no errors, exactly one sorry warning (DG4Aux.dg_eight, line 211).
- RESULT: STALLED. Blocker: DG4Aux.dg_eight : DeGiorgi.DeGiorgi_conclusion 8 (open De Giorgi conjecture, dim 8).
