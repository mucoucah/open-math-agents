# Relay notes for wp-find-the-value-of-the-de-bruijn-newman-constant (prize: )


## Leg 2: fable  (06:48, 16 min, ended: exit)
File stats: proved lemmas 20, sorries 1, lines 218 (was 0 / 1 / 10)
# notes_fable: wp-find-the-value-of-the-de-bruijn-newman-constant (relay leg 2, 29 Nov, stopped ~06:50)

## Verdict on the target
Statement is FAITHFUL (Phi series, H_t cosine integral on Ioi 0, Lambda = sInf of times with only real zeros).
Lambda = 0 is EQUIVALENT TO THE RIEMANN HYPOTHESIS (Lambda <= 0) plus Rodgers-Tao (Lambda >= 0).
No junk-value shortcut: the set is [Lambda_true, oo), nonempty and bounded below, so Lean sInf is the true constant.
The hint (Alpoge RH library, leanprover-community/riemann-hypothesis, certified 2026-11-21) is UNVERIFIED:
nothing of that kind exists locally (searched ext/, lemmas/, openai_import/, solved-examples/), network is off limits.
Do not spend more legs here unless that library is actually on disk.

## Approach
Reduce Lambda = 0 to three named inputs; everything else is proved and compiles.

## Compiled (direct lake env lean, about 50 s; the ONLY warning is the sorry in deep_inputs)
namespace OMA.DBN:
- order part: S, Lambda_eq_sInf, mem_S_iff, nonneg_of_mem_S, Lambda_nonneg_of, Lambda_nonpos_of,
  Lambda_eq_zero_of (weak form: arbitrarily small t in S), Lambda_eq_zero_of_zero_mem
- symmetry: H_neg, H_neg_eq_zero_iff
- xi bridge: xi (entire normalisation via completedRiemannZeta_0), xi_zero, xi_one, xi_eq_of_ne,
  completedRiemannZeta_eq_zero_of_xi_eq_zero, completedRiemannZeta_ne_zero_of_one_lt_re,
  riemannZeta_zero_nontrivial_of_xi_eq_zero, re_eq_half_of_xi_eq_zero (uses Mathlib RiemannHypothesis),
  half_add_I_mul_re, real_zeros_of_RH_of_xi_identity, Lambda_eq_zero_of_RT_RH_xi
- OMA.solution is proved from deep_inputs via Lambda_eq_zero_of_RT_RH_xi.

## Exact remaining gap (ONE sorry: OMA.DBN.deep_inputs, a conjunction of three inputs)
(1) Rodgers-Tao 2018: forall t < 0, exists z, H t z = 0 and z.im != 0.   [deep, proved in the literature]
(2) Mathlib RiemannHypothesis.                                          [OPEN as far as can be verified here]
(3) exists c != 0, forall z, H 0 z = c * xi (1/2 + I*z/2)  (true with c = 1/8; classical, provable, heavy:
    theta modularity + Mellin transform + two integrations by parts).
Natural reduction file: H1 = (1), H2 = (2), H3 = (3); main = Lambda_eq_zero_of_RT_RH_xi.

## Dead ends
- Local search for an RH / de Bruijn-Newman / Rodgers-Tao Lean library: none.
- oma_check.sh on a file with sorry only returns lint forbidden sorry (and may block on the remote PC);
  use the direct compile:
  cd /workspace/left-to-solve/repo/.oma/formal-conjectures && lake env lean <abs path>  (the OMAStatements olean exists locally).
