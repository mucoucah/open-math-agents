# Relay notes for Erdos697.erdos_697.variants.delta_lt (prize: )


## Leg 2: codex  (16:20, 0 min, ended: exit)
File stats: proved lemmas 0, sorries 1, lines 10 (was 0 / 1 / 10)
(the model wrote no notes; see partial_codex.lean)

## Leg 1: gemini  (09:13, 13 min, ended: exit)
File stats: proved lemmas 4, sorries 0, lines 250 (was 0 / 1 / 10)
# Handover Notes — Erdos697.erdos_697.variants.delta_lt (Gemini leg 1)

## Status
- `proofs/Erdos697.erdos_697.variants.delta_lt.lean` contains a **complete, compiling, 0-sorry, 0-warning** proof of `Erdos697.erdos_697.variants.delta_lt`.
- Blocked ONLY by an **upstream `sorryAx` baked into the statement type** (`Erdos697.δ`).

## Approach (all compiled, 0 sorries)
- Let `B = Real.exp ((m : ℝ) ^ α)` and `D = {d < ⌈B⌉₊ | d ≡ 1 [MOD m] ∧ 1 < (d : ℝ) < B}`.
- Let `P = D.prod id` (positive since every `d ∈ D` has `d > 1`). Every `d ∈ D` divides `P`, so `p n := ∃ d ∈ D, d ∣ n` is `P`-periodic.
- `periodic_hasDensity` proves `Set.HasDensity {n | p n} (((Finset.range P).filter p).card / P)` without referencing `Erdos697.density_exists` in our proof body; uniqueness of limits gives `Erdos697.δ m α = ((Finset.range P).filter p).card / P`.
- `card_multiples_in_range` gives `((Finset.range P).filter (d ∣ ·)).card = P / d` for `d ∣ P`, so union bound over `D` gives `δ m α ≤ ∑ d ∈ D, 1 / (d : ℝ)`.
- If `D = ∅`, `0 < (m^α + 1) / m`. If `D` is nonempty, let `K = D.sup (fun d => (d - 1) / m) ≥ 1`. Every `d ∈ D` has the form `k * m + 1` with `1 ≤ k ≤ K` and `K < K * m + 1 = dmax < B`, so `Real.log K < m^α`.
- `sum_inv_Icc_le_one_add_log` proves `∑ k ∈ Icc 1 K, 1/k ≤ 1 + log K` by telescoping `Real.log_le_sub_one_of_pos`. Thus `∑_{d∈D} 1/d ≤ (1/m) ∑_{k=1}^K 1/k ≤ (1 + log K)/m < (m^α + 1)/m`.

## Compiled Declarations in `proofs/Erdos697.erdos_697.variants.delta_lt.lean`
- `sum_inv_Icc_le_one_add_log`
- `card_multiples_in_range`
- `periodic_hasDensity`
- `OMA.solution` (0 sorries, 0 errors, 0 warnings)

## Exact Remaining Blocker (Infrastructure / Upstream)
- `tools/check.sh` rejects with:
  `verdict: rejected`, `reason: "uses forbidden axioms: sorryAx"`, `log: "'OMA.solution' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]"`
- Root cause: in pinned `formal-conjectures` (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`), `FormalConjectures/ErdosProblems/697.lean` defines:
  `noncomputable def δ (m : ℕ) (α : ℝ) : ℝ := (density_exists m α).choose`
  where `Erdos697.density_exists` has proof `by sorry`.
- Because `Erdos697.δ` appears in the **type** of `type_of% @Erdos697.erdos_697.variants.delta_lt`, ANY theorem mentioning `Erdos697.δ` in its type (even `theorem test : ∀ m α, Erdos697.δ m α = Erdos697.δ m α := fun _ _ => rfl`) reports `sorryAx` under `#print axioms`.
- Verification with `tools/oma_audit.lean` (`#oma_axioms OMA.solution skipping Erdos697.density_exists`) reports ONLY `[propext, Classical.choice, Quot.sound]`, proving our proof introduces zero `sorryAx`.

## Dead Ends / Do Not Repeat
- Do not spend further proof legs trying to eliminate `sorryAx` from `OMA.solution` by changing the proof body: `OMA.solution` already has 0 sorries and does not reference `Erdos697.density_exists`; `sorryAx` comes solely from `Erdos697.δ` inside `type_of% @Erdos697.erdos_697.variants.delta_lt`.
- Resolving acceptance requires either proving `Erdos697.density_exists` in upstream `formal-conjectures` (note `proofs/Erdos697.density_exists.lean` is already merged here) or having the checker skip `Erdos697.density_exists` in axiom auditing.
