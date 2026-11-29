# Relay notes for Erdos390.erdos_390 (prize: )


## Leg 2: fable  (07:39, 6 min, ended: exit)
File stats: proved lemmas 191, sorries 1, lines 3213 (was 188 / 0 / 3142)
# fable leg notes: Erdos390.erdos_390 (root target, OPEN Erdos problem) -- 29 Nov 2026 07:39 CT

## Warning for the next leg
The inherited file was NOT a partial proof of this target. existing_lean_port had staged a verbatim copy
of the merged R1.H1 proof (first line import OMAReductions.R_Erdos390_erdos_390_R1, and
OMA.solution : OMA.R_Erdos390_erdos_390_R1.H1). Lint rejected it: wrong first line, wrong OMA.solution.
So the relay stat (sorry=0) was about the wrong statement. Backup of that inherited file:
.oma/scratch/erdos390_inherited_h1port_backup.lean

## Approach (done this leg)
Rebuilt proofs/Erdos390.erdos_390.lean with the header the checker requires
(import FormalConjectures.ErdosProblems.<<390>> ; theorem OMA.solution : type_of% @Erdos390.erdos_390).
Body = the H1 proof inlined unchanged (sections PNTX_*, namespace FactorWindow; FactorWindow.done is now
stated explicitly, no OMAReductions name) + the glue of reduction R1 (by sntntHb) inside OMA.solution.
CREDIT header added (sntntHb R1 PR 16794; JamesSlash H1; marcusbuffett 2152; ppleskov 11666; PNT+ port).

## What compiles (direct lake env lean on the full file: exit 0, 15 s wall, no errors)
- everything inherited (chebyshev_asymptotic, FactorWindow.budget_le, many_mid, done = EGS lower bound)
- FactorWindow.two_sided (new, split out of done): eventually 0 <= u, u * log n <= 80 n, n <= 120 u log n
  where u = f n - 2n
- Glue390.ratio_bounded (new): eventually 1/120 <= u / (n / log n) <= 80  (both EGS halves; the boundedness
  any liminf/limsup route to convergence needs)
- Glue390.g_pos
- OMA.solution (uses FactorWindow.done chebyshev_asymptotic + Glue390.ratio_converges)
Lint (python3 -I tools/lint.py proofs/Erdos390.erdos_390.lean data/catalog.json): only error is forbidden sorry.

## Exact remaining gap: ONE sorry
Glue390.ratio_converges :
  exists L : R, Tendsto (fun n : N => ((Erdos390.f n : R) - 2 * n) / ((n : R) / Real.log n)) atTop (nhds L)
This is word for word the open step Erdos390.erdos_390.R1.H2, i.e. the open Erdos problem itself
(existence of the asymptotic constant). A proof of R1.H2 plugs in at that lemma with no other change.

## Dead ends / do not repeat
- ext/plby-lean-proofs/src/latest/ErdosProblems/Erdos390 is only Poisson-Dickman tools (6 files, 104 KB);
  its own header says it does not assert a solution of Problem 390. Nothing there closes the gap.
- The claimed Lean proof (ShouqiaoW/erdos, 390/lean, commit 61325b1) is NOT on this machine and there is
  no network. Without that source the gap is research-level; do not spend a leg on it.
- Do not call oma_check.sh while the sorry is there (lint rejects before compiling; may block on the PC queue).

## Files
- proofs/Erdos390.erdos_390.lean : current partial (3214 lines, one sorry at Glue390.ratio_converges)
- .oma/scratch/e390_onesorry_ok_0737.lean : earlier compiled version without two_sided / ratio_bounded
- .oma/scratch/e390_glue_test.lean : 50-line glue test (H1 and theta stubbed)
Compile recipe (15 s): cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path>
