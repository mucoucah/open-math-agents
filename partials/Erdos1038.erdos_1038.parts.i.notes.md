# Relay notes for Erdos1038.erdos_1038.parts.i (prize: )


## Leg 2: fable  (07:01, 11 min, ended: exit)
File stats: proved lemmas 2, sorries 1, lines 109 (was 1 / 0 / 32)
# notes_fable: Erdos1038.erdos_1038.parts.i (leg 2, fable, 29 Nov 2026)

## State of proofs/Erdos1038.erdos_1038.parts.i.lean
- The inherited file was NOT a partial in contest format: it was a verbatim copy of plby/lean-proofs
  `src/latest/ErdosProblems/Erdos1038.lean` (first import `ErdosProblems.Erdos1038.CompleteProof`, no OMA.answer,
  no OMA.solution). Lint would reject it on line 1. Rewritten into the contest format (06:57):
  - line 1 `import FormalConjectures.ErdosProblems.«1038»`, CREDIT header (Shouqiao Wang claim 8 + plby port)
  - helper defs `OMA.qCeiling H s A IsSoftRoot qSoft exteriorEquation uMinus uPlus Lambda IsLambdaMinimizer qStar L`
    (copied from plby `Erdos1038/Definitions.lean`, OMA-prefixed)
  - `noncomputable def OMA.answer : ℝ≥0∞ := ENNReal.ofReal OMA.L`
  - `theorem OMA.core : ENNReal.ofReal OMA.L = ⨅ f : {...}, volume {...} := by sorry`   <- the ONLY sorry
  - `theorem OMA.solution` (exact brief statement) := `intro h; rw [h]; exact OMA.core`
- `python3 -I tools/lint.py proofs/Erdos1038.erdos_1038.parts.i.lean data/catalog.json`: only error is forbidden sorry.
- Direct compile status: see bottom of this file.

## Exact remaining gap
`OMA.core`: infimum of the sublevel measure = ENNReal.ofReal L, L = Lambda qStar (about 1.8344304757626615).
This is the first conjunct `infimumLength = ENNReal.ofReal L` of `Erdos1038.mainTheorem` in
/workspace/left-to-solve/ext/plby-lean-proofs/src/latest/ErdosProblems/Erdos1038/ (Statement.lean, CompleteProof.lean).
The bridge is definitional: their `infimumLength` unfolds to exactly our iInf (IsAdmissible is the same predicate).

## Why it cannot be closed in a leg (dead end, do not retry the port)
- The source proof is 3194 modules, 229516 lines, 8.09 MB of Lean (840 HighKPlatformConstantTable chunks,
  265 AffineTable chunks, 6 x 264 AffineCorner chunks, ...). A submission must be ONE file importing only
  FormalConjectures + Mathlib, checked under `timeout 1200`. Inlining 8 MB of numeric certificate tables is far beyond
  that; same situation as Erdos970 (OpenAI 813-module proof).
- No Mathlib-level shortcut: the value is a transcendental constant fixed by an optimisation; the merged siblings only
  give 2^(4/3)-1 <= inf < 1.835, which does not pin it.
- Splitting core into lower bound + attaining sequence only raises the sorry count (2 instead of 1); not done.

## Flags for a human
- OMA.answer is the CLAIMED value (erdosproblems.com still lists 1038 as open; claim not refereed).
- Lint only scans the body of OMA.answer; the helper defs use sInf to select roots of explicit equations
  (qSoft, uMinus, uPlus, qStar), never the infimum of the quantity asked for. A person should confirm this counts
  as an explicit answer.
- Did NOT use the trick of hiding the iInf in a helper def (that would be a restatement of the question).

## Compiled lemma added 06:58 (no sorry in it)
- `OMA.core_of_bounds (hlb) (hub) : ENNReal.ofReal OMA.L = ⨅ ...` where
  hlb = for every admissible f, ofReal L <= volume {|f| < 1};
  hub = for every real eps > 0 there is an admissible f with volume {|f| < 1} <= ofReal (L + eps).
  It is NOT used by OMA.core (that would make 2 sorries). It is the ready-made `main` step for a reduction leg
  (H1 = lower bound, H2 = near-extremal polynomials). Caveat for that leg: reduction lint allows no helper defs, so
  L must be inlined in H1/H2 (e.g. quantify over reals qSoft, qStar, uMinus, uPlus satisfying the defining
  equations, or restate with the numeric enclosure only if the claim is weakened accordingly).

## Compile log
- 06:57 direct `lake env lean` (from repo/.oma/formal-conjectures): 0 errors, 1 warning `declaration uses sorry`
  at OMA.core. OMA.solution closes with `exact OMA.core` (so the filter instance matches the upstream statement).
- 07:00 with OMA.core_of_bounds added: 0 errors, same single sorry warning (OMA.core). Compile 8 s idle, 105 s loaded.
- oma_check.sh was NOT run: the file still has a sorry, so the verdict would only be `lint: forbidden sorry`.

## Result
STALLED. Sorry count 1 (the inherited file had 0 sorries but was unusable: wrong import, no OMA.solution).
Blocker: OMA.core needs the full Wang proof (3194 modules, 8 MB); no single-file route.
