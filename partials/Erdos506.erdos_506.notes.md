# Relay notes for Erdos506.erdos_506 (prize: )


## Leg 2: fable  (10:21, 10 min, ended: no_progress_10m)
File stats: proved lemmas 273, sorries 1, lines 5600 (was 287 / 1 / 5836)
# notes_fable: Erdos506.erdos_506 (answer-type, OPEN for 4 <= n <= 393) -- relay leg 2, 2026-11-29

## Approach
Answer-type target (key in data/placeholders.json): file must have
`noncomputable def OMA.answer : N -> N` and
`theorem OMA.solution : Erdos506.erdos_506.answer = OMA.answer -> type_of% @Erdos506.erdos_506`.
The inherited leg-1 file was a raw copy of plby Erdos506 (namespace Erdos506, own theorem named erdos_506, wrong
OMA.solution form, lint errors: #print axioms, @[ext], namespace of the problem). Backup:
.oma/scratch/e506/inherited_plby_raw_backup.lean.
Rebuilt the file = merged proofs/Erdos506.erdos_506.variants.large_n.lean (Pavel Pleskov PR #11201, namespaces
E506P + OMA506Bridge, same plby lemmas, CREDIT header added) + new answer-type tail (.oma/scratch/e506/tail.lean).

## What is in the file
- E506P.* (all plby lemmas, incl. E506P.erdos_506 for n > 393) and OMA506Bridge.* (numCircles_eq etc.): from merged file.
- OMA506.large : for 393 < n, IsLeast {..} ((n-1).choose 2 + 1 - (n-1)/2) in formal-conjectures form. Proved.
- OMA.answer n = if 393 < n then (n-1)*(n-2)/2 + 1 - (n-1)/2 else OMA506.smallData.1 n
  (lint forbids the word choose inside the OMA.answer body, hence (n-1)*(n-2)/2).
- OMA.solution: proved from OMA506.large and OMA506.smallData.
- ONE open item: `OMA506.smallData : {f // forall n, 4 <= n -> n <= 393 -> IsLeast {..} (f n)}` (explicit table + proof).

## Exact remaining gap
The exact minimum number of circles for every 4 <= n <= 393 (open research problem; erdosproblems says decidable
but nobody has done it). Must be an explicit table; choice / sInf of the quantity is forbidden (answer rule + lint).

## Paper facts (mine, not formalised)
- n=4: min 3. n=5: min 5 (two 3-point lines through a common point c, other four points concyclic).
- n=8: min <= 18 < 19 = large-range formula (cube stereographic from a face-centre direction: two concentric
  aligned squares; 20 generalised circles, 2 of them lines). So the formula is NOT the answer on all of 6..393.
- Useful invariant: #circles = #(planes spanned by >=3 of the n points on S^2) - #(those through the projection point).
- n=6: formula value 9 (5 on a circle + centre); complete quadrilateral gives 10 (at most 2 of its 3 quadrilaterals
  are cyclic: radical axes = 3 diagonals, never concurrent). Minimum for n=6,7 not determined.

## Dead ends
- Do not define OMA.answer by Classical.choose / sInf (smallData is trivially inhabited by choice; forbidden).
- Do not use the large-range formula as the table for small n (false at n=8).
