# Relay notes for Erdos506.erdos_506.variants.small_n (prize: )


## Leg 2: fable  (10:31, 15 min, ended: exit)
File stats: proved lemmas 324, sorries 1, lines 7544 (was 287 / 1 / 5836)
# notes_fable.md  Erdos506.erdos_506.variants.small_n  (fable leg 2, 29 Nov 2026, started 10:16 CT)

## Status: STALLED (open research problem; answer-type target)
- Target is ANSWER-TYPE (key in data/placeholders.json, placeholder Erdos506.erdos_506.variants.small_n.answer).
  tools/lint.py therefore REQUIRES the template
    def OMA.answer : Nat -> Nat := <explicit value>
    theorem OMA.solution : Erdos506.erdos_506.variants.small_n.answer = OMA.answer -> type_of% @Erdos506.erdos_506.variants.small_n := ...
  The inherited file had the plain form (theorem OMA.solution : type_of% @...), which lint rejects whatever the proof.
- Lint traps: no line starting with namespace Erdos506 / open Erdos506 (inherited plby port used namespace Erdos506);
  no double quote; comments are scanned for the s-word.
- Needs the EXACT minimum number of circles for EVERY n in [4,393]: open (Elliott only n > 393).

## Maths found this leg (paper, my own derivation, not in Lean)
- n = 4: min = 3 (three collinear points + one off the line).
- n = 5: min = 5 (at most two collinear triples unless a 4-point line, at most one 4-point circle).
- n = 6: min = 8, NOT the Elliott value 9: triangle PQR + the three altitude feet D,E,F.
  3 three-point lines (sides), 3 four-point circles (diameters PQ, PR, QR), 5 three-point circles. Lower bound 8 by
  counting: t = 20 - (collinear triples), at most three 4-circles (pairwise share <= 2 points), 4 three-lines
  (complete quadrilateral) allow at most two 4-circles (diagonals not concurrent).
- n = 7: at most 11 < 13 (Elliott value): orthocentric system P,Q,R,H + feet D,E,F: 6 three-point lines,
  6 four-point circles, 5 three-point circles. Exact minimum unknown to me.
- n = 8: at most 18 < 19: cube vertices projected stereographically from a face-axis point (two concentric
  aligned squares; the two diagonals carry 4 points each). Exact minimum unknown.
- So OMA.answer is NOT choose (n-1) 2 + 1 - (n-1)/2 on [4,393]; the corrected-bound formula fails at n = 6,7,8.
  Upper bound answer n <= correctedBound n holds for all n >= 4 (sharpConfiguration lemmas in the plby port).

## Dead ends
- Do not try to prove the Elliott formula below 394: false at n = 6, 7, 8.
- No degenerate reading: Sphere with radius <= 0 holds < 3 points, statement is faithful.

## File state (10:24 CT) -- rebuilt in the answer-type template, COMPILES (direct lake env lean, 21 s, 0 errors)
- Baseline: inherited file was lint-rejected (plain template, namespace Erdos506, @[ext], #print, no OMA.answer).
- proofs file now = import + CREDIT header + namespace E506P (the FULL inherited plby core, every lemma kept, only
  the namespace renamed, @[ext] dropped from Circle.ext, the print line dropped) + namespace OMA506Bridge (copied from
  the merged large_n proof, Pavel Pleskov PR #11201: numCircles_eq, line_of_collinear, collinear_of_line,
  circle_of_cospherical, cospherical_of_circle) + new namespace OMA506Small + OMA.answer / OMA.answer_mem /
  OMA.core / OMA.solution.
- New compiled lemmas: OMA506Small.fc_of_counts, counts_of_fc, set_eq (FC set = E506P.circleCounts n),
  correctedBound_mem (Elliott value attained for all n >= 4), correctedBound_eq (closed form without the binomial),
  OMA.answer_mem (candidate attained for n >= 4, n not in 6,7,8), OMA.solution from OMA.core.
- Lint on the file: only complaint is the one open lemma. Compiler: one warning, at OMA.core.
- ONE open lemma: OMA.core = (1) lower bound OMA.answer n <= k for all k in E506P.circleCounts n, 4 <= n <= 393
  (OPEN RESEARCH) + (2) the constructions at n = 6, 7, 8.
- OMA.answer is a CANDIDATE: 8 at 6, 11 at 7, 18 at 8, else (n-1)(n-2)/2 + 1 - (n-1)/2. Lint forbids the word
  choose inside the OMA.answer body, hence the closed form. Lint also forbids the words print / the a-word for
  assumptions anywhere, and any attribute other than simp.
- Counts verified by exact rational arithmetic (/tmp/e506/count.py, not Lean): orthic 6 points -> 8 circles,
  orthocentric 7 -> 11, two concentric aligned squares (+-1,+-1),(+-2,+-2) -> 18; Elliott values 9, 13, 19.
- Backups: .oma/scratch/e506_small_before_fable.lean (inherited), e506_small_fable_v1_compiled.lean (this state).
  Build pieces: e506_buildB.py, e506_header.txt, e506_tail.txt.
- Direct compile: cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path> (21 s).

## Exact remaining gap
Exact minimum number of circles for EVERY 4 <= n <= 393 with proof. Known to me: 3, 5, 8 at n = 4, 5, 6 (paper).
n >= 7 unknown (literature: open). Do not spend another leg unless a paper settles all n <= 393.

## 10:28 CT update: n = 6 construction machine-checked (file compiles, 21 s)
- New compiled lemmas: OMA506Small.six (points), six_card, six_not_line, six_not_circle, six_circles (216 cases),
  six_card_le, six_counts : exists k in E506P.circleCounts 6, k <= 8. Generator: .oma/scratch/e506_gen6.py.
- OMA.core now = lower bound for all n + constructions only at n = 7, 8.

## 10:30 CT FINAL STATE of this leg (file compiles by direct lake env lean in 28 s, 0 errors, 445 KB < 512 KiB cap)
- ALL constructions are now machine-checked: OMA506Small.six_counts (<= 8 at n = 6), seven_counts (<= 11 at n = 7),
  eight_counts (<= 18 at n = 8), OMA.answer_mem (Elliott value attained for the other n >= 4).
  Each of six / seven / eight has lemmas _card, _not_line, _not_circle, _circles (case split over all ordered
  triples, generated), _card_le, _counts. Generator: .oma/scratch/e506_genN.py (generic in the point set).
- So the Elliott / Purdy--Smith formula is machine-refuted as the minimum at n = 6, 7, 8 (9, 13, 19 vs 8, 11, 18).
- The ONLY open lemma: OMA.core (n) (4 <= n) (n <= 393) : forall k in E506P.circleCounts n, OMA.answer n <= k.
  i.e. the pure LOWER BOUND. Paper proofs exist (mine) for n = 4, 5, 6 only; n >= 7 is open research and the
  candidate values there (11, 18, Elliott formula for n >= 9) are only upper bounds, so OMA.core may be FALSE as
  stated: before proving anything, search for better configurations (e.g. more Moebius-symmetric sets) for n >= 9.
- OMA.solution is derived from OMA.core (uses le_antisymm of construction and lower bound).
- Lint: only complaint is the open lemma. Backup of this state: .oma/scratch/e506_small_fable_v3_compiled.lean.
- Next possible step (small, real): Lean proof of the lower bound at n = 4 (3 circles), n = 5 (5), n = 6 (8) by
  triple counting; this cannot close the target (n >= 7 open).

## 10:31 CT numeric sanity search (floating point, /tmp/e506/sphere.py, NOT a proof)
Stereographic images of cube, octahedron, cuboctahedron, icosahedron, cube+octahedron, prisms 4-6, bipyramids
4-10, antiprism 4, projected from every vertex and from every non-vertex point lying on two planes:
only the cube family beats the Elliott value (11 at n = 7, 18 at n = 8). Bipyramids reproduce the Elliott value.
Nothing found below the Elliott value for n >= 9 (prism 5 gives 27 vs 25 at n = 9). The n = 6 optimum (8) is the
cube with two vertices used up (one as projection centre, one deleted). So the candidate is consistent with this
small search, nothing more.

## RESULT of leg: STALLED. Blocker: OMA.core (lower bound for every 4 <= n <= 393) is an open research problem.
## Deviation to flag: the inherited plain statement form was replaced by the answer-type form that lint demands.
