/-
CREDIT:
Reduction chain and proved steps adapted from the merged upstream files of
https://github.com/lefttosolve2/open-math-agents (contestant work, credit the authors):
  reductions/wp-unique-games-conjecture.R1.lean by @hadijannat (PR 13145),
  reductions/wp-unique-games-conjecture.R1.H2.R1.lean, .R1.H2.R1.H1.R1.lean, .R1.H2.R1.H1.R1.H2.R1.lean,
  proofs/wp-unique-games-conjecture.R1.H1.lean (PR 26821) and proofs/wp-unique-games-conjecture.R1.H2.R1.H2.lean
  (PR 31332) by @my-other-github-account.
Those files include code adapted from OpenAI, The Unique Games Theorem (2026), https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6 (lean/OAI/Computability/UniqueGames and the bin-packing
Cook-Levin development), Apache License 2.0.
The split of the amplification step is adapted from the open pull request 131219 by @pmcao
(reductions/wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean, lefttosolve2/open-math-agents).
Namespace OMAProof.DS is a pruned port of OpenAI, The Unique Games Theorem (2026), https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, lean/OAI/Computability/UniqueGames (Foundations, Games,
Repetition: the Dinur-Steurer projection-game repetition bound final_repetition_value), Apache License 2.0.
Namespace UGBridge11 derives the binary 3SAT step from the statement of the comparator challenge
lean/ComparatorChallenges/UniqueGamesTheorem.lean (OAI.UniqueGamesTheorem.theorem11) of the same repository.
Ported with credit instead of proving from scratch (no-duplicates rule, 28 Nov 11:08 CT).
-/

import OMAStatements.S_wp_unique_games_conjecture
import Mathlib

-- ===== merged reduction wp-unique-games-conjecture.R1 =====
section
-- Reduction wp-unique-games-conjecture.R1 of Unique games conjecture
-- Credit: @hadijannat
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of the Unique Games Conjecture to 3-Coloring NP-hardness and 3-Coloring-to-UGC

This reduction proves general sequential composition for `OMA.S_wp_unique_games_conjecture.PolyTime`
(`TM2ComputableInPolyTime` with finite stack alphabets) inside `main`, including a constructive
output-length growth bound, and decomposes the Unique Games Conjecture into two steps:

* `H1` (known step): every language in `InNP` reduces in `PolyTime` to 3-Coloring of
  finite graphs encoded as `n * n` adjacency-matrix bitstrings.
* `H2` (core step): 3-Coloring reduces in `PolyTime` to `(1 - δ, ε)`-Gap Unique Games with
  `k` colors for all sufficiently small `ε, δ > 0`.
-/

namespace OMA.R_wp_unique_games_conjecture_R1

/-- Cook-Levin / Karp NP-hardness of 3-Coloring on `n * n` adjacency-matrix bitstrings. -/
def H1 : Prop :=
  ∀ L : List Bool → Prop, OMA.S_wp_unique_games_conjecture.InNP L →
    ∃ f : List Bool → List Bool,
      OMA.S_wp_unique_games_conjecture.PolyTime id id f ∧
      ∀ x, L x ↔ ∃ (n : ℕ) (c : Fin n → Fin 3),
        (f x).length = n * n ∧
        ∀ i j : Fin n, (f x).getD (i.val * n + j.val) false = true → c i ≠ c j

/-- Polynomial-time gap reduction from 3-Coloring to `(1 - δ, ε)`-Gap Unique Games. -/
def H2 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε δ : ℝ, 0 < ε → ε < ε₀ → 0 < δ → δ < ε₀ →
      ∃ (k : ℕ) (g : List Bool → OMA.S_wp_unique_games_conjecture.Instance k),
        OMA.S_wp_unique_games_conjecture.PolyTime id
          OMA.S_wp_unique_games_conjecture.Instance.bits g ∧
        ∀ y,
          ((∃ (n : ℕ) (c : Fin n → Fin 3),
              y.length = n * n ∧
              ∀ i j : Fin n, y.getD (i.val * n + j.val) false = true → c i ≠ c j) →
            ∃ a, 1 - δ ≤ (g y).fraction a) ∧
          ((¬ ∃ (n : ℕ) (c : Fin n → Fin 3),
              y.length = n * n ∧
              ∀ i j : Fin n, y.getD (i.val * n + j.val) false = true → c i ≠ c j) →
            ∀ a, (g y).fraction a ≤ ε)

open Turing OMA.S_wp_unique_games_conjecture

lemma rIn_single {σ : Type} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    ∃ n ≤ 1, (flip bind f)^[n] (some a) = some b :=
  ⟨1, le_rfl, h⟩

lemma rIn_trans {σ : Type} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ n ≤ m₁, (flip bind f)^[n] (some a) = some b)
    (h₂ : ∃ n ≤ m₂, (flip bind f)^[n] (some b) = c) :
    ∃ n ≤ m₁ + m₂, (flip bind f)^[n] (some a) = c := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply, e₁, e₂]

lemma rIn_mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : ∃ n ≤ m, (flip bind f)^[n] (some a) = b) (hm : m ≤ m') :
    ∃ n ≤ m', (flip bind f)^[n] (some a) = b := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn.trans hm, e⟩

lemma eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

lemma iterate_none {σ : Type} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- Sequential composition of polynomial-time `FinTM2` computations with finite stacks. -/
lemma polyTime_comp {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool}
    {ec : γ → List Bool} {f : α → β} {g : β → γ}
    (hf : PolyTime ea eb f) (hg : PolyTime eb ec g) :
    PolyTime ea ec (g ∘ f) := by
  obtain ⟨c₁, hfin₁⟩ := hf
  obtain ⟨c₂, hfin₂⟩ := hg
  let M₁ := c₁.tm
  let M₂ := c₂.tm
  let e₁_out : M₁.Γ M₁.k₁ ≃ Bool := c₁.outputAlphabet
  let e₂_in : M₂.Γ M₂.k₀ ≃ Bool := c₂.inputAlphabet
  let pushBound : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → ℕ :=
    @TM2.Stmt.rec M₁.K M₁.Γ M₁.Λ M₁.σ (fun _ => ℕ)
      (fun _ _ _ ih => ih + 1)
      (fun _ _ _ ih => ih)
      (fun _ _ _ ih => ih)
      (fun _ _ ih => ih)
      (fun _ _ _ ih₁ ih₂ => max ih₁ ih₂)
      (fun _ => 0)
      0
  have stepAux_len : ∀ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
      (S : ∀ k, List (M₁.Γ k)) (k' : M₁.K),
      ((TM2.stepAux q v S).stk k').length ≤ (S k').length + pushBound q := by
    intro q
    induction q with
    | push k fn q ih =>
      intro v S k'
      simp only [TM2.stepAux]
      have hupd : ((Function.update S k (fn v :: S k)) k').length ≤ (S k').length + 1 := by
        by_cases hk : k' = k
        · subst hk
          simp
        · simp [hk]
      have hrec := ih v (Function.update S k (fn v :: S k)) k'
      change ((TM2.stepAux q v (Function.update S k (fn v :: S k))).stk k').length ≤
        (S k').length + (pushBound q + 1)
      omega
    | peek k fn q ih =>
      intro v S k'
      exact ih (fn v (S k).head?) S k'
    | pop k fn q ih =>
      intro v S k'
      simp only [TM2.stepAux]
      have hupd : ((Function.update S k (S k).tail) k').length ≤ (S k').length := by
        by_cases hk : k' = k
        · subst hk
          simp
        · simp [hk]
      have hrec := ih (fn v (S k).head?) (Function.update S k (S k).tail) k'
      change ((TM2.stepAux q (fn v (S k).head?) (Function.update S k (S k).tail)).stk k').length ≤
        (S k').length + pushBound q
      omega
    | load fn q ih =>
      intro v S k'
      exact ih (fn v) S k'
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k'
      simp only [TM2.stepAux]
      cases fn v
      · simp only [Bool.cond_false]
        have hrec := ih₂ v S k'
        have hle : pushBound q₂ ≤ max (pushBound q₁) (pushBound q₂) := le_max_right _ _
        change ((TM2.stepAux q₂ v S).stk k').length ≤
          (S k').length + max (pushBound q₁) (pushBound q₂)
        omega
      · simp only [Bool.cond_true]
        have hrec := ih₁ v S k'
        have hle : pushBound q₁ ≤ max (pushBound q₁) (pushBound q₂) := le_max_left _ _
        change ((TM2.stepAux q₁ v S).stk k').length ≤
          (S k').length + max (pushBound q₁) (pushBound q₂)
        omega
    | goto fn =>
      intro v S k'
      simp [TM2.stepAux]
    | halt =>
      intro v S k'
      simp [TM2.stepAux]
  let B : ℕ := letI := M₁.ΛFin; Finset.univ.sup fun l : M₁.Λ => pushBound (M₁.m l)
  have step_len : ∀ (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ),
      M₁.step c = some c' → ∀ k', (c'.stk k').length ≤ (c.stk k').length + B := by
    intro c c' hstep k'
    rcases c with ⟨_ | l, v, S⟩
    · simp [FinTM2.step, TM2.step] at hstep
    · simp only [FinTM2.step, TM2.step] at hstep
      cases hstep
      have h1 := stepAux_len (M₁.m l) v S k'
      have h2 : pushBound (M₁.m l) ≤ B := by
        letI := M₁.ΛFin
        exact Finset.le_sup (f := fun l : M₁.Λ => pushBound (M₁.m l)) (Finset.mem_univ l)
      change ((TM2.stepAux (M₁.m l) v S).stk k').length ≤ (S k').length + B
      omega
  have iter_len : ∀ (t : ℕ) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ),
      (flip bind M₁.step)^[t] (some c) = some c' →
      ∀ k', (c'.stk k').length ≤ (c.stk k').length + B * t := by
    intro t
    induction t with
    | zero =>
      intro c c' h k'
      simp only [Function.iterate_zero, id_eq] at h
      cases h
      simp
    | succ t ih =>
      intro c c' h k'
      rw [Function.iterate_succ_apply] at h
      rcases hstep : M₁.step c with _ | c₁
      · change (flip bind M₁.step)^[t] (M₁.step c) = some c' at h
        rw [hstep, iterate_none] at h
        cases h
      · change (flip bind M₁.step)^[t] (M₁.step c) = some c' at h
        rw [hstep] at h
        have h1 := step_len c c₁ hstep k'
        have h2 := ih c₁ c' h k'
        have hmul : B * (t + 1) = B * t + B := by ring
        omega
  have out_len : ∀ a : α, (eb (f a)).length ≤ (ea a).length + B * c₁.time.eval (ea a).length := by
    intro a
    obtain ⟨⟨t, ht⟩, hle⟩ := c₁.outputsFun a
    have hkl := iter_len t (initList M₁ (List.map c₁.inputAlphabet.invFun (ea a)))
      (haltList M₁ (List.map c₁.outputAlphabet.invFun (eb (f a)))) ht M₁.k₁
    have hhalt : ((haltList M₁ (List.map c₁.outputAlphabet.invFun (eb (f a)))).stk M₁.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hinit_all : ∀ k : M₁.K,
        ((initList M₁ (List.map c₁.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      simp only [initList]
      by_cases hk : k = M₁.k₀
      · subst hk
        simp
      · simp [hk]
    have hinit := hinit_all M₁.k₁
    have hmul : B * t ≤ B * c₁.time.eval (ea a).length := Nat.mul_le_mul_left B hle
    omega
  let G : M₁.K ⊕ M₂.K ⊕ Unit → Type := fun k =>
    match k with
    | Sum.inl k => M₁.Γ k
    | Sum.inr (Sum.inl k) => M₂.Γ k
    | Sum.inr (Sum.inr ()) => Bool
  let liftStmt₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt G (M₁.Λ ⊕ M₂.Λ ⊕ Fin 2) (M₁.σ × M₂.σ × Option Bool) :=
    @TM2.Stmt.rec M₁.K M₁.Γ M₁.Λ M₁.σ
      (fun _ => TM2.Stmt G (M₁.Λ ⊕ M₂.Λ ⊕ Fin 2) (M₁.σ × M₂.σ × Option Bool))
      (fun k fn _ ih => TM2.Stmt.push (Sum.inl k) (fun v => fn v.1) ih)
      (fun k fn _ ih => TM2.Stmt.peek (Sum.inl k) (fun v o => (fn v.1 o, v.2)) ih)
      (fun k fn _ ih => TM2.Stmt.pop (Sum.inl k) (fun v o => (fn v.1 o, v.2)) ih)
      (fun fn _ ih => TM2.Stmt.load (fun v => (fn v.1, v.2)) ih)
      (fun fn _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => fn v.1) ih₁ ih₂)
      (fun fn => TM2.Stmt.goto (fun v => Sum.inl (fn v.1)))
      (TM2.Stmt.goto (fun _ => Sum.inr (Sum.inr 0)))
  let liftStmt₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt G (M₁.Λ ⊕ M₂.Λ ⊕ Fin 2) (M₁.σ × M₂.σ × Option Bool) :=
    @TM2.Stmt.rec M₂.K M₂.Γ M₂.Λ M₂.σ
      (fun _ => TM2.Stmt G (M₁.Λ ⊕ M₂.Λ ⊕ Fin 2) (M₁.σ × M₂.σ × Option Bool))
      (fun k fn _ ih => TM2.Stmt.push (Sum.inr (Sum.inl k)) (fun v => fn v.2.1) ih)
      (fun k fn _ ih => TM2.Stmt.peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) ih)
      (fun k fn _ ih => TM2.Stmt.pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, fn v.2.1 o, v.2.2)) ih)
      (fun fn _ ih => TM2.Stmt.load (fun v => (v.1, fn v.2.1, v.2.2)) ih)
      (fun fn _ _ ih₁ ih₂ => TM2.Stmt.branch (fun v => fn v.2.1) ih₁ ih₂)
      (fun fn => TM2.Stmt.goto (fun v => Sum.inr (Sum.inl (fn v.2.1))))
      TM2.Stmt.halt
  let prog : M₁.Λ ⊕ M₂.Λ ⊕ Fin 2 →
      TM2.Stmt G (M₁.Λ ⊕ M₂.Λ ⊕ Fin 2) (M₁.σ × M₂.σ × Option Bool) :=
    fun q => match q with
    | Sum.inl l => liftStmt₁ (M₁.m l)
    | Sum.inr (Sum.inl l) => liftStmt₂ (M₂.m l)
    | Sum.inr (Sum.inr p) =>
      if p = 0 then
        .pop (Sum.inl M₁.k₁) (fun v o => (v.1, v.2.1, o.map e₁_out)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inr ())) (fun v => v.2.2.getD false) <|
              .goto fun _ => Sum.inr (Sum.inr 0))
            (.goto fun _ => Sum.inr (Sum.inr 1))
      else
        .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, v.2.1, o)) <|
          .branch (fun v => v.2.2.isSome)
            (.push (Sum.inr (Sum.inl M₂.k₀)) (fun v => e₂_in.symm (v.2.2.getD false)) <|
              .goto fun _ => Sum.inr (Sum.inr 1))
            (.goto fun _ => Sum.inr (Sum.inl M₂.main))
  let N : FinTM2 :=
    letI := M₁.kFin
    letI := M₂.kFin
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    letI := M₁.σFin
    letI := M₂.σFin
    { K := M₁.K ⊕ M₂.K ⊕ Unit
      k₀ := Sum.inl M₁.k₀
      k₁ := Sum.inr (Sum.inl M₂.k₁)
      Γ := G
      Λ := M₁.Λ ⊕ M₂.Λ ⊕ Fin 2
      main := Sum.inl M₁.main
      σ := M₁.σ × M₂.σ × Option Bool
      initialState := (M₁.initialState, M₂.initialState, none)
      Γk₀Fin := M₁.Γk₀Fin
      m := prog }
  have hfinN : FiniteStacks N := by
    intro k
    rcases k with k | (k | ⟨⟩)
    · exact hfin₁ k
    · exact hfin₂ k
    · exact inferInstance
  let mk (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (aux : List Bool) :
      ∀ k : M₁.K ⊕ M₂.K ⊕ Unit, List (G k) :=
    fun k => match k with
    | Sum.inl k => S₁ k
    | Sum.inr (Sum.inl k) => S₂ k
    | Sum.inr (Sum.inr ()) => aux
  have upd_inl (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (aux : List Bool)
      (k : M₁.K) (v : List (G (Sum.inl k))) :
      Function.update (mk S₁ S₂ aux) (Sum.inl k) v = mk (Function.update S₁ k v) S₂ aux := by
    funext k'
    rcases k' with k' | (k' | ⟨⟩)
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
    · simp [Function.update, mk]
    · simp [Function.update, mk]
  have upd_mid (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (aux : List Bool)
      (k : M₂.K) (v : List (G (Sum.inr (Sum.inl k)))) :
      Function.update (mk S₁ S₂ aux) (Sum.inr (Sum.inl k)) v =
        mk S₁ (Function.update S₂ k v) aux := by
    funext k'
    rcases k' with k' | (k' | ⟨⟩)
    · simp [Function.update, mk]
    · by_cases h : k' = k
      · subst h
        simp [Function.update, mk]
      · simp [Function.update, mk, h]
    · simp [Function.update, mk]
  have upd_aux (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (aux aux' : List Bool) :
      Function.update (mk S₁ S₂ aux) (Sum.inr (Sum.inr ())) aux' = mk S₁ S₂ aux' := by
    funext k'
    rcases k' with k' | (k' | ⟨⟩) <;> simp [Function.update, mk]
  let liftCfg₁ (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) : N.Cfg :=
    ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 0)),
      (c.var, M₂.initialState, none), mk c.stk (fun _ => []) []⟩
  let cfg₀ (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k)) (aux : List Bool) : N.Cfg :=
    ⟨some (Sum.inr (Sum.inr 0)), (M₁.initialState, M₂.initialState, o), mk S₁ (fun _ => []) aux⟩
  let cfg₁ (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k)) (aux : List Bool)
      (S₂ : ∀ k, List (M₂.Γ k)) : N.Cfg :=
    ⟨some (Sum.inr (Sum.inr 1)), (M₁.initialState, M₂.initialState, o), mk S₁ S₂ aux⟩
  let liftCfg₂ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) : N.Cfg :=
    ⟨c.l.map (Sum.inr ∘ Sum.inl), (M₁.initialState, c.var, none), mk (fun _ => []) c.stk []⟩
  have stepAux_lift₁ : ∀ (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
      (S : ∀ k, List (M₁.Γ k)),
      TM2.stepAux (liftStmt₁ q) (v, M₂.initialState, none) (mk S (fun _ => []) []) =
        liftCfg₁ (TM2.stepAux q v S) := by
    intro q v S
    induction q generalizing v S with
    | push k fn q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inl k) (fun v => fn v.1) (liftStmt₁ q))
        (v, M₂.initialState, none) (mk S (fun _ => []) []) = _
      simp only [TM2.stepAux]
      rw [upd_inl]
      exact ih _ _
    | peek k fn q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inl k) (fun v o => (fn v.1 o, v.2)) (liftStmt₁ q))
        (v, M₂.initialState, none) (mk S (fun _ => []) []) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k fn q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inl k) (fun v o => (fn v.1 o, v.2)) (liftStmt₁ q))
        (v, M₂.initialState, none) (mk S (fun _ => []) []) = _
      simp only [TM2.stepAux]
      rw [upd_inl]
      exact ih _ _
    | load fn q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (fn v.1, v.2)) (liftStmt₁ q))
        (v, M₂.initialState, none) (mk S (fun _ => []) []) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch fn q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => fn v.1) (liftStmt₁ q₁) (liftStmt₁ q₂))
        (v, M₂.initialState, none) (mk S (fun _ => []) []) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases fn v <;> rfl
    | goto fn => rfl
    | halt => rfl
  have step_lift₁ : ∀ (l : M₁.Λ) (v : M₁.σ) (S : ∀ k, List (M₁.Γ k)),
      N.step (liftCfg₁ ⟨some l, v, S⟩) = some (liftCfg₁ (TM2.stepAux (M₁.m l) v S)) := by
    intro l v S
    show some (TM2.stepAux (liftStmt₁ (M₁.m l)) (v, M₂.initialState, none)
      (mk S (fun _ => []) [])) = _
    rw [stepAux_lift₁]
    rfl
  have iterate_lift₁ : ∀ (n : ℕ) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ),
      (flip bind M₁.step)^[n] (some c) = some c' →
      (flip bind N.step)^[n] (some (liftCfg₁ c)) = some (liftCfg₁ c') := by
    intro n
    induction n with
    | zero =>
      intro c c' h
      simp only [Function.iterate_zero, id_eq] at h
      cases h
      rfl
    | succ n ih =>
      intro c c' h
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c with ⟨_ | l, v, S⟩
      · have hnone : M₁.step ⟨none, v, S⟩ = none := rfl
        change (flip bind M₁.step)^[n] (M₁.step ⟨none, v, S⟩) = some c' at h
        rw [hnone, iterate_none] at h
        cases h
      · have hstep : N.step (liftCfg₁ ⟨some l, v, S⟩) =
            some (liftCfg₁ (TM2.stepAux (M₁.m l) v S)) := step_lift₁ l v S
        change (flip bind M₁.step)^[n] (some (TM2.stepAux (M₁.m l) v S)) = some c' at h
        change (flip bind N.step)^[n] (N.step (liftCfg₁ ⟨some l, v, S⟩)) = _
        rw [hstep]
        exact ih _ _ h
  have stepAux_lift₂ : ∀ (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ)
      (S : ∀ k, List (M₂.Γ k)),
      TM2.stepAux (liftStmt₂ q) (M₁.initialState, v, none) (mk (fun _ => []) S []) =
        liftCfg₂ (TM2.stepAux q v S) := by
    intro q v S
    induction q generalizing v S with
    | push k fn q ih =>
      change TM2.stepAux (TM2.Stmt.push (Sum.inr (Sum.inl k)) (fun v => fn v.2.1) (liftStmt₂ q))
        (M₁.initialState, v, none) (mk (fun _ => []) S []) = _
      simp only [TM2.stepAux]
      rw [upd_mid]
      exact ih _ _
    | peek k fn q ih =>
      change TM2.stepAux (TM2.Stmt.peek (Sum.inr (Sum.inl k))
        (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt₂ q))
        (M₁.initialState, v, none) (mk (fun _ => []) S []) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | pop k fn q ih =>
      change TM2.stepAux (TM2.Stmt.pop (Sum.inr (Sum.inl k))
        (fun v o => (v.1, fn v.2.1 o, v.2.2)) (liftStmt₂ q))
        (M₁.initialState, v, none) (mk (fun _ => []) S []) = _
      simp only [TM2.stepAux]
      rw [upd_mid]
      exact ih _ _
    | load fn q ih =>
      change TM2.stepAux (TM2.Stmt.load (fun v => (v.1, fn v.2.1, v.2.2)) (liftStmt₂ q))
        (M₁.initialState, v, none) (mk (fun _ => []) S []) = _
      simp only [TM2.stepAux]
      exact ih _ _
    | branch fn q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch (fun v => fn v.2.1) (liftStmt₂ q₁) (liftStmt₂ q₂))
        (M₁.initialState, v, none) (mk (fun _ => []) S []) = _
      simp only [TM2.stepAux, ih₁, ih₂]
      cases fn v <;> rfl
    | goto fn => rfl
    | halt => rfl
  have step_lift₂ : ∀ (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ),
      N.step (liftCfg₂ c) = (M₂.step c).map liftCfg₂ := by
    intro c
    rcases c with ⟨_ | l, v, S⟩
    · rfl
    · show some (TM2.stepAux (liftStmt₂ (M₂.m l)) (M₁.initialState, v, none)
        (mk (fun _ => []) S [])) = _
      rw [stepAux_lift₂]
      rfl
  have iterate_lift₂ : ∀ (n : ℕ) (o : Option (TM2.Cfg M₂.Γ M₂.Λ M₂.σ)),
      (flip bind N.step)^[n] (o.map liftCfg₂) = ((flip bind M₂.step)^[n] o).map liftCfg₂ := by
    intro n o
    have hs : Function.Semiconj (Option.map liftCfg₂) (flip bind M₂.step) (flip bind N.step) := by
      intro o
      rcases o with _ | c
      · rfl
      · show (M₂.step c).map liftCfg₂ = N.step (liftCfg₂ c)
        rw [step_lift₂]
    exact ((hs.iterate_right n) o).symm
  have step_rev_nil : ∀ (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k)) (aux : List Bool),
      S₁ M₁.k₁ = [] →
      N.step (cfg₀ o S₁ aux) = some (cfg₁ none S₁ aux (fun _ => [])) := by
    intro o S₁ aux hS
    show some (TM2.stepAux (prog (Sum.inr (Sum.inr 0)))
      (M₁.initialState, M₂.initialState, o) (mk S₁ (fun _ => []) aux)) = _
    have hupd : Function.update S₁ M₁.k₁ [] = S₁ := by
      rw [← hS, Function.update_eq_self]
    dsimp only [prog]
    simp [TM2.stepAux, mk, hS, upd_inl, cfg₁]
    rw [hupd]
    rfl
  have step_rev_cons : ∀ (o : Option Bool) (S₁ : ∀ k, List (M₁.Γ k))
      (x : M₁.Γ M₁.k₁) (rest : List (M₁.Γ M₁.k₁)) (aux : List Bool),
      S₁ M₁.k₁ = x :: rest →
      N.step (cfg₀ o S₁ aux) =
        some (cfg₀ (some (e₁_out x)) (Function.update S₁ M₁.k₁ rest) (e₁_out x :: aux)) := by
    intro o S₁ x rest aux hS
    show some (TM2.stepAux (prog (Sum.inr (Sum.inr 0)))
      (M₁.initialState, M₂.initialState, o) (mk S₁ (fun _ => []) aux)) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, hS, upd_inl, upd_aux, cfg₀]
    rfl
  have step_copy_nil : ∀ (o : Option Bool) (S₂ : ∀ k, List (M₂.Γ k)),
      N.step (cfg₁ o (fun _ => []) [] S₂) =
        some (liftCfg₂ ⟨some M₂.main, M₂.initialState, S₂⟩) := by
    intro o S₂
    show some (TM2.stepAux (prog (Sum.inr (Sum.inr 1)))
      (M₁.initialState, M₂.initialState, o) (mk (fun _ => []) S₂ [])) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, liftCfg₂]
    rfl
  have step_copy_cons : ∀ (o : Option Bool) (b : Bool) (aux : List Bool)
      (S₂ : ∀ k, List (M₂.Γ k)),
      N.step (cfg₁ o (fun _ => []) (b :: aux) S₂) =
        some (cfg₁ (some b) (fun _ => []) aux
          (Function.update S₂ M₂.k₀ (e₂_in.symm b :: S₂ M₂.k₀))) := by
    intro o b aux S₂
    show some (TM2.stepAux (prog (Sum.inr (Sum.inr 1)))
      (M₁.initialState, M₂.initialState, o) (mk (fun _ => []) S₂ (b :: aux))) = _
    dsimp only [prog]
    simp [TM2.stepAux, mk, upd_aux, upd_mid, cfg₁]
    rfl
  have rev_run : ∀ (l : List (M₁.Γ M₁.k₁)) (S₁ : ∀ k, List (M₁.Γ k))
      (aux : List Bool) (o : Option Bool),
      S₁ M₁.k₁ = l →
      ∃ n ≤ l.length + 1, (flip bind N.step)^[n] (some (cfg₀ o S₁ aux)) =
        some (cfg₁ none (Function.update S₁ M₁.k₁ []) ((l.map e₁_out).reverse ++ aux)
          (fun _ => [])) := by
    intro l
    induction l with
    | nil =>
      intro S₁ aux o hS
      have hupd : Function.update S₁ M₁.k₁ [] = S₁ := by
        rw [← hS, Function.update_eq_self]
      rw [hupd]
      simpa using rIn_single (step_rev_nil o S₁ aux hS)
    | cons x l ih =>
      intro S₁ aux o hS
      have h1 := rIn_single (step_rev_cons o S₁ x l aux hS)
      have h2 := ih (Function.update S₁ M₁.k₁ l) (e₁_out x :: aux) (some (e₁_out x)) (by simp)
      have htrans := rIn_trans h1 h2
      simp only [Function.update_idem] at htrans
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using htrans
  have copy_run : ∀ (aux : List Bool) (o : Option Bool) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ n ≤ aux.length + 1, (flip bind N.step)^[n] (some (cfg₁ o (fun _ => []) aux S₂)) =
        some (liftCfg₂ ⟨some M₂.main, M₂.initialState,
          Function.update S₂ M₂.k₀ ((aux.map e₂_in.symm).reverse ++ S₂ M₂.k₀)⟩) := by
    intro aux
    induction aux with
    | nil =>
      intro o S₂
      simp only [List.map_nil, List.reverse_nil, List.nil_append, Function.update_eq_self]
      exact rIn_single (step_copy_nil o S₂)
    | cons b aux ih =>
      intro o S₂
      have h1 := rIn_single (step_copy_cons o b aux S₂)
      have h2 := ih (some b) (Function.update S₂ M₂.k₀ (e₂_in.symm b :: S₂ M₂.k₀))
      have htrans := rIn_trans h1 h2
      simp only [Function.update_idem] at htrans
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using htrans
  have initList_N (l : List (M₁.Γ M₁.k₀)) :
      initList N l = liftCfg₁ (initList M₁ l) := by
    simp only [initList, liftCfg₁, N]
    congr 1
    funext k
    rcases k with k | (k | ⟨⟩)
    · by_cases h : k = M₁.k₀
      · subst h
        simp [mk]
      · simp [mk, h]
    · simp [mk]
    · simp [mk]
  have initList_M₂ (l : List (M₂.Γ M₂.k₀)) :
      liftCfg₂ ⟨some M₂.main, M₂.initialState, Function.update (fun _ => []) M₂.k₀ l⟩ =
        liftCfg₂ (initList M₂ l) := by
    simp only [initList]
    congr 3
    funext k
    by_cases h : k = M₂.k₀
    · subst h
      simp
    · rw [Function.update_of_ne h, dif_neg h]
  have haltList_lift₂ (out₂ : List (M₂.Γ M₂.k₁)) :
      liftCfg₂ (haltList M₂ out₂) = haltList N out₂ := by
    simp only [liftCfg₂, haltList, N]
    congr 1
    funext k
    rcases k with k | (k | ⟨⟩)
    · simp [mk]
    · by_cases h : k = M₂.k₁
      · subst h
        simp [mk]
      · simp [mk, h]
    · simp [mk]
  let p₁ : Polynomial ℕ := Polynomial.X + Polynomial.C B * c₁.time
  let totalPoly : Polynomial ℕ :=
    c₁.time + Polynomial.C 2 * (p₁ + 1) + c₂.time.comp p₁
  refine ⟨{ tm := N
            inputAlphabet := c₁.inputAlphabet
            outputAlphabet := c₂.outputAlphabet
            time := totalPoly
            outputsFun := fun a => ?_ }, hfinN⟩
  set inp₁ : List (M₁.Γ M₁.k₀) := List.map c₁.inputAlphabet.invFun (ea a)
  set out₁ : List (M₁.Γ M₁.k₁) := List.map c₁.outputAlphabet.invFun (eb (f a))
  set inp₂ : List (M₂.Γ M₂.k₀) := List.map c₂.inputAlphabet.invFun (eb (f a))
  set out₂ : List (M₂.Γ M₂.k₁) := List.map c₂.outputAlphabet.invFun (ec (g (f a)))
  have hrun₁ : ∃ n ≤ c₁.time.eval (ea a).length,
      (flip bind N.step)^[n] (some (initList N inp₁)) =
        some (liftCfg₁ (haltList M₁ out₁)) := by
    obtain ⟨⟨t, ht⟩, hle⟩ := c₁.outputsFun a
    refine ⟨t, hle, ?_⟩
    rw [initList_N]
    exact iterate_lift₁ t (initList M₁ inp₁) (haltList M₁ out₁) ht
  have hrev_start : liftCfg₁ (haltList M₁ out₁) = cfg₀ none (haltList M₁ out₁).stk [] := rfl
  have hstk₁ : (haltList M₁ out₁).stk M₁.k₁ = out₁ := by simp [haltList]
  have hclear₁ : Function.update (haltList M₁ out₁).stk M₁.k₁ [] = fun _ => [] := by
    let s₁ : ∀ k, List (M₁.Γ k) := (haltList M₁ out₁).stk
    show Function.update s₁ M₁.k₁ [] = fun _ => []
    funext k
    by_cases h : k = M₁.k₁
    · subst h
      exact Function.update_self M₁.k₁ [] s₁
    · rw [Function.update_of_ne h]
      simp [s₁, haltList, h]
  have hrun_rev : ∃ n ≤ (eb (f a)).length + 1,
      (flip bind N.step)^[n] (some (liftCfg₁ (haltList M₁ out₁))) =
        some (cfg₁ none (fun _ => []) (eb (f a)).reverse (fun _ => [])) := by
    rw [hrev_start]
    have hr := rev_run out₁ (haltList M₁ out₁).stk [] none hstk₁
    rw [hclear₁] at hr
    have hmap : out₁.map e₁_out = eb (f a) := by
      simp [out₁, e₁_out]
    have hlen : out₁.length = (eb (f a)).length := by simp [out₁]
    rw [hlen, hmap, List.append_nil] at hr
    exact hr
  have hrun_copy : ∃ n ≤ (eb (f a)).length + 1,
      (flip bind N.step)^[n] (some (cfg₁ none (fun _ => []) (eb (f a)).reverse (fun _ => []))) =
        some (liftCfg₂ (initList M₂ inp₂)) := by
    have hc := copy_run (eb (f a)).reverse none (fun _ => [])
    have hlen : (eb (f a)).reverse.length = (eb (f a)).length := by simp
    have hinp : ((eb (f a)).reverse.map e₂_in.symm).reverse ++ [] = inp₂ := by
      simp [inp₂, e₂_in, List.map_reverse]
    rw [hlen, hinp, initList_M₂] at hc
    exact hc
  have hrun₂ : ∃ n ≤ c₂.time.eval (eb (f a)).length,
      (flip bind N.step)^[n] (some (liftCfg₂ (initList M₂ inp₂))) =
        some (haltList N out₂) := by
    obtain ⟨⟨t, ht⟩, hle⟩ := c₂.outputsFun (f a)
    refine ⟨t, hle, ?_⟩
    have := iterate_lift₂ t (some (initList M₂ inp₂))
    change (flip bind N.step)^[t] (Option.map liftCfg₂ (some (initList M₂ inp₂))) = _
    rw [this]
    refine (congrArg (Option.map liftCfg₂) ht).trans ?_
    show some (liftCfg₂ (haltList M₂ out₂)) = _
    rw [haltList_lift₂]
  have hrun : ∃ n ≤ c₁.time.eval (ea a).length + ((eb (f a)).length + 1) +
      ((eb (f a)).length + 1) + c₂.time.eval (eb (f a)).length,
      (flip bind N.step)^[n] (some (initList N inp₁)) = some (haltList N out₂) :=
    rIn_trans (rIn_trans (rIn_trans hrun₁ hrun_rev) hrun_copy) hrun₂
  have hb : c₁.time.eval (ea a).length + ((eb (f a)).length + 1) +
      ((eb (f a)).length + 1) + c₂.time.eval (eb (f a)).length ≤
      totalPoly.eval (ea a).length := by
    have hlen := out_len a
    have hev₂ := eval_mono c₂.time hlen
    have hp₁ : p₁.eval (ea a).length = (ea a).length + B * c₁.time.eval (ea a).length := by
      simp [p₁]
    have htot : totalPoly.eval (ea a).length =
        c₁.time.eval (ea a).length + 2 * (p₁.eval (ea a).length + 1) +
          c₂.time.eval (p₁.eval (ea a).length) := by
      simp only [totalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_comp]
    rw [htot, hp₁]
    omega
  exact Classical.choice (by
    obtain ⟨n, hle, he⟩ := rIn_mono hrun hb
    exact ⟨⟨⟨n, he⟩, hle⟩⟩)

theorem main : H1 → H2 → type_of% @OMA.S_wp_unique_games_conjecture.main := by
  intro h1 h2
  obtain ⟨ε₀, hε₀, h2⟩ := h2
  refine ⟨ε₀, hε₀, fun ε δ hε hε' hδ hδ' => ?_⟩
  obtain ⟨k, g, hg_poly, hg_gap⟩ := h2 ε δ hε hε' hδ hδ'
  refine ⟨k, fun L hL => ?_⟩
  obtain ⟨f, hf_poly, hf_iff⟩ := h1 L hL
  refine ⟨g ∘ f, polyTime_comp hf_poly hg_poly, fun x => ?_⟩
  obtain ⟨hyes, hno⟩ := hg_gap (f x)
  constructor
  · intro hx
    exact hyes ((hf_iff x).mp hx)
  · intro hx
    exact hno (fun hcol => hx ((hf_iff x).mpr hcol))

end OMA.R_wp_unique_games_conjecture_R1
end

-- ===== merged reduction wp-unique-games-conjecture.R1.H2.R1 =====
section
-- Reduction wp-unique-games-conjecture.R1.H2.R1 of step wp-unique-games-conjecture.R1.H2
-- Credit: @my-other-github-account

/-!
# Split 3-Coloring-to-Gap-Unique-Games through binary 3SAT

Both hypotheses pass through the language of canonically encoded three-slot formulas.
A clause is three literals; a literal is a variable name `m` and a sign `s`. It is written as
`s`, then each bit of `Nat.bits m` (least significant first) preceded by `true`, then `false`.
A clause is `true` followed by its three literals, and the formula ends with `false`. A formula
is satisfied by `a : ℕ → Bool` when every clause has a literal with `a m = s`.

This is exactly the binary 3SAT language `BinaryLanguage.language` of the Lean development of
OpenAI, The Unique Games Theorem (2026), https://github.com/openai/math
(lean/ComparatorChallenges/UniqueGamesTheorem.lean at commit
3344da59991ed94f9ba711217b29c1d760badfa6): its decoder accepts precisely these canonical
strings, which is why the language is spelled out here by its encoder.

* `H1` is that development's Unique Games Theorem (`OAI.UniqueGamesTheorem.theorem11`) in the
  instance encoding of `OMA.S_wp_unique_games_conjecture`: for all small `ε, δ > 0`, binary 3SAT
  reduces in polynomial time, with finite stack alphabets, to the `(1 - δ, ε)` gap problem for
  unique label cover with `k` colors.
* `H2` is Karp's reduction from 3-Coloring of `n * n` adjacency-matrix bit strings to binary 3SAT.

`main` composes them with `polyTime_comp` from the parent reduction.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1

/-- The Unique Games Theorem for binary 3SAT, in the encoding of the statement. -/
def H1 : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε δ : ℝ, 0 < ε → ε < ε₀ → 0 < δ → δ < ε₀ →
      ∃ (k : ℕ) (g : List Bool → OMA.S_wp_unique_games_conjecture.Instance k),
        OMA.S_wp_unique_games_conjecture.PolyTime id
          OMA.S_wp_unique_games_conjecture.Instance.bits g ∧
        ∀ x : List Bool,
          ((∃ cs : List (Fin 3 → ℕ × Bool),
          x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
            (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧
          ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∃ a, 1 - δ ≤ (g x).fraction a) ∧
          (¬ (∃ cs : List (Fin 3 → ℕ × Bool),
          x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
            (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧
          ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) → ∀ a, (g x).fraction a ≤ ε)

/-- 3-Coloring of square adjacency matrices reduces in polynomial time to binary 3SAT. -/
def H2 : Prop :=
  ∃ f : List Bool → List Bool, OMA.S_wp_unique_games_conjecture.PolyTime id id f ∧
    ∀ y : List Bool, (∃ cs : List (Fin 3 → ℕ × Bool),
          f y = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
            (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧
          ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2) ↔
      ∃ (n : ℕ) (c : Fin n → Fin 3), y.length = n * n ∧
        ∀ i j : Fin n, y.getD (i.val * n + j.val) false = true → c i ≠ c j

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1.H2 := by
  rintro ⟨ε₀, hε₀, h1⟩ ⟨f, hf, hfl⟩
  refine ⟨ε₀, hε₀, fun ε δ hε hε' hδ hδ' => ?_⟩
  obtain ⟨k, g, hg, hgap⟩ := h1 ε δ hε hε' hδ hδ'
  refine ⟨k, g ∘ f, OMA.R_wp_unique_games_conjecture_R1.polyTime_comp hf hg,
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · exact (hgap (f y)).1 ((hfl y).2 hy)
  · exact (hgap (f y)).2 (fun h => hy ((hfl y).1 h))

end OMA.R_wp_unique_games_conjecture_R1_H2_R1
end

-- ===== merged reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1 =====
section
-- Reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1 of step wp-unique-games-conjecture.R1.H2.R1.H1
-- Credit: @my-other-github-account
/-! Factor the reduction through near-satisfiable ternary parity systems on distinct names.
Adapted from OpenAI, The Unique Games Theorem, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
BinaryParityReduction and FromMatrixGap. Multiplicities are retained in the occurrence list. -/
namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1
open OMA.S_wp_unique_games_conjecture
def H1 : Prop :=
  let Table := (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}
  let bits := fun t : Table => ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap fun n => List.replicate n true ++ [false]
  let distinct := fun t : Table => ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let success := fun (t : Table) (a : Fin t.1 → Bool) =>
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) / t.2.val.length
  let Sat3 := fun x : List Bool => ∃ cs : List (Fin 3 → ℕ × Bool),
    x = (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
      (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false] ∧
    ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2
  ∀ ξ : ℚ, 0 < ξ → ξ < 1/100 → ∃ f : List Bool → Table,
  PolyTime id bits f ∧ ∀ x, distinct (f x) ∧
    (Sat3 x → ∃ a, 1-ξ ≤ success (f x) a) ∧ (¬Sat3 x → ∀ a, success (f x) a ≤ 4/5)

def H2 : Prop :=
  let Table := (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}
  let bits := fun t : Table => ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap fun n => List.replicate n true ++ [false]
  let distinct := fun t : Table => ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let success := fun (t : Table) (a : Fin t.1 → Bool) =>
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) / t.2.val.length
  ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 →
  ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1/100 ∧ ∃ (k : ℕ) (g : Table → Instance k),
  PolyTime bits Instance.bits g ∧ ∀ t, distinct t →
    ((∃ a, 1-ξ ≤ success t a) → ∃ a, 1-δ ≤ (g t).fraction a) ∧
    ((∀ a, success t a ≤ 4/5) → ∀ a, (g t).fraction a ≤ ε)

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1.H1 := by
  intro p q
  refine ⟨1/2, by norm_num, fun ε δ hε hε' hδ hδ' => ?_⟩
  obtain ⟨ξ, hξ, hξ', k, g, hg, h⟩ := q ε δ hε hε' hδ hδ'
  obtain ⟨f, hf, h'⟩ := p ξ hξ hξ'
  refine ⟨k, g ∘ f, OMA.R_wp_unique_games_conjecture_R1.polyTime_comp hf hg, fun x => ?_⟩
  exact ⟨(h _ (h' x).1).1 ∘ (h' x).2.1, (h _ (h' x).1).2 ∘ (h' x).2.2⟩
end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1
end

-- ===== merged reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1 =====
section
-- Reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1 of step wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2
-- Credit: @my-other-github-account
/-! Adapted from OpenAI, The Unique Games Theorem, 3344da59, MatrixGap and FromMatrixGap.
The intermediate occurrence list need not be simple. A single coordinate system witnesses
binary translations, and repetitions count separately in the 99/100 soundness bound. -/
namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1
open OMA.S_wp_unique_games_conjecture
def H1 : Prop :=
  let Table := (n : ℕ) × {r : List (Fin n × Fin n × Fin n × Bool) // r ≠ []}
  let bits := fun t : Table => ([t.1, t.2.val.length] ++ t.2.val.flatMap fun e =>
    [e.1.val, e.2.1.val, e.2.2.1.val, if e.2.2.2 then 1 else 0]).flatMap fun n => List.replicate n true ++ [false]
  let distinct := fun t : Table => ∀ e ∈ t.2.val, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2.1 ∧ e.2.1 ≠ e.2.2.1
  let success := fun (t : Table) (a : Fin t.1 → Bool) =>
    (t.2.val.countP (fun e => (xor (xor (a e.1) (a e.2.1)) (a e.2.2.1)) == e.2.2.2) : ℚ) / t.2.val.length
  let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
    ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
  ∀ d : ℚ, 0 < d → ∃ ξ : ℚ, 0 < ξ ∧ ξ < 1/100 ∧
    ∃ (q s : ℕ) (_ : 2 ≤ q) (_ : 1 ≤ s) (c : Fin q ≃ (Fin s → ZMod 2)) (f : Table → Mat q),
    PolyTime bits mb f ∧ (∀ t, trans c (f t)) ∧ ∀ t, distinct t →
      ((∃ a, 1-ξ ≤ success t a) → ∃ a, 1-(d:ℝ) ≤ frac (f t) a) ∧
      ((∀ a, success t a ≤ 4/5) → ∀ a, frac (f t) a ≤ 99/100)

def H2 : Prop :=
  let Mat := fun q : ℕ => (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []}
  let mb := fun {q} (G : Mat q) => ([G.1,q,G.2.val.length] ++ G.2.val.flatMap fun e =>
    [e.1.val,e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap unary
  let frac := fun {q} (G : Mat q) (a : Fin G.1 → Fin q) =>
    (G.2.val.countP (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / G.2.val.length
  let trans := fun {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) (G : Mat q) =>
    ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v
  ∀ ε δ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1/2 → ∃ d : ℚ, 0 < d ∧
    ∀ (q s : ℕ), 2 ≤ q → 1 ≤ s → ∀ c : Fin q ≃ (Fin s → ZMod 2),
    ∃ (k : ℕ) (g : {G : Mat q // trans c G} → Instance k), PolyTime (fun z => mb z.val) Instance.bits g ∧
    ∀ z, ((∃ a, 1-(d:ℝ) ≤ frac z.val a) → ∃ a, 1-δ ≤ (g z).fraction a) ∧
      ((∀ a, frac z.val a ≤ 99/100) → ∀ a, (g z).fraction a ≤ ε)

theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro A B ε δ hε hε' hδ hδ'
  obtain ⟨d,hd,B⟩ := B ε δ hε hε' hδ hδ'
  obtain ⟨ξ,hξ,hξ',q,s,hq,hs,c,f,⟨m,hm⟩,tr,hf⟩ := A d hd
  obtain ⟨k,g,hg,h⟩ := B q s hq hs c
  let lift := fun t => (⟨f t,tr t⟩ : {G // ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v})
  refine ⟨ξ,hξ,hξ',k,g ∘ lift,OMA.R_wp_unique_games_conjecture_R1.polyTime_comp (f := lift) ⟨{m with outputsFun := m.outputsFun},hm⟩ hg, fun t ht => ?_⟩
  exact ⟨(h _).1 ∘ (hf t ht).1, (h _).2 ∘ (hf t ht).2⟩
end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1
end

-- ===== open PR 131219 by pmcao: reduction of the amplification step =====
section
/-!
# Reduction of the amplification step: Dinur-Steurer repetition + constructive amplification

`H1` is the Dinur-Steurer alphabet-free parallel repetition bound for projection
games, stated over raw finite data (a normalized weight function and an
acceptance predicate with the projection property); the rate is
`(1 - 1/10240000)^t` from a base value at most `1 - 1/800`.

`H2` is the constructive amplification: for every error pair there are `d`, `t`
and a polynomial-time transformation of translation multigraphs into simple
unique-games instances whose completeness and soundness clauses hold, the
soundness clause consuming the raw repetition bound (as in `H1`) for the
subdivided edge list of the input.

`main` derives that raw repetition bound from `H1` applied to the subdivided
game (base value at most `399/400` by the four-edge subdivision counting bound)
and passes it to `H2`.
-/

namespace OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_wp_unique_games_conjecture

namespace Helpers

theorem countP_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a => (f a).countP p).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons]

/-- `find?` returns the element when it is the only one satisfying the test. -/
theorem find?_some_of_unique {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), p x = true → x ∈ l → (∀ y ∈ l, p y = true → y = x) →
      l.find? p = some x
  | [], x, _, hmem, _ => by cases hmem
  | a :: l, x, hx, hmem, huniq => by
      cases hp : p a with
      | true =>
          have hax : a = x := huniq a (List.Mem.head _) hp
          subst hax
          rw [List.find?_cons, hp]
      | false =>
          rw [List.find?_cons, hp]
          have hxl : x ∈ l := by
            rcases List.mem_cons.mp hmem with h | h
            · rw [h] at hx; rw [hx] at hp; exact absurd hp (by simp)
            · exact h
          exact find?_some_of_unique p l x hx hxl
            (fun y hy hy' => huniq y (List.Mem.tail _ hy) hy')

/-- A `Nodup` mapped list means the map is injective on members. -/
theorem eq_of_nodup_map {α β : Type} (g : α → β) :
    ∀ (l : List α) (a b : α), (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: l, a, b, hnodup, ha, hb, hg => by
      have hd := List.nodup_cons.mp hnodup
      have hnotin : g x ∉ List.map g l := hd.1
      have key : ∀ u ∈ x :: l, ∀ v ∈ x :: l, g u = g v → u = v := by
        intro u hu v hv huv
        rcases List.mem_cons.mp hu with hu | hu
        · rcases List.mem_cons.mp hv with hv | hv
          · rw [hu, hv]
          · have hgx : g x = g v := by rw [← hu]; exact huv
            exact absurd (show g x ∈ List.map g l by rw [hgx]; exact List.mem_map_of_mem hv)
              hnotin
        · rcases List.mem_cons.mp hv with hv | hv
          · have hgx : g x = g u := by rw [← hv]; exact huv.symm
            exact absurd (show g x ∈ List.map g l by rw [hgx]; exact List.mem_map_of_mem hu)
              hnotin
          · exact eq_of_nodup_map g l u v hd.2 hu hv huv
      exact key a ha b hb hg


theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem vec_add_self {s : ℕ} (v : Fin s → ZMod 2) : v + v = 0 :=
  funext fun j => zmod2_add_self (v j)


/-! ## The char-2 flip for translation constraints -/

/-- For a translation constraint over `Fin s → ZMod 2`, the two orientations of
the satisfaction test coincide (char 2). -/
theorem char2_flip {q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2)) {π : Equiv.Perm (Fin q)}
    {u : Fin s → ZMod 2} (hu : ∀ i, c (π i) = c i + u) (x y : Fin q) :
    decide (y = π x) = decide (x = π y) := by
  have h1 : ∀ x y : Fin q, y = π x → x = π y := by
    intro x y h
    have hcy : c y = c x + u := by rw [← hu x]; rw [h]
    have hcpx : c (π y) = c y + u := hu y
    have hz : c x + u + u = c x := by rw [add_assoc, vec_add_self, add_zero]
    have : c (π y) = c x := by rw [hcpx, hcy]; omega
    exact (c.injective this).symm
  by_cases hh : y = π x
  · rw [decide_eq_true hh, decide_eq_true (h1 x y hh)]
  · have hny : ¬ (x = π y) := fun hc => hh (h1 y x hc)
    rw [decide_eq_false hh, decide_eq_false hny]


/-- The four gadget edges for one occurrence, with the auxiliary vertices taken
as parameters: `u - p`, `m - p`, `m - r`, `v - r` (the last carries `π`). -/
private def subQuad' {n q Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    (m : Fin (n + Q)) (p r : Fin (Q + Q)) :
    List (Fin (n + Q) × Fin (Q + Q) × Equiv.Perm (Fin q)) :=
  [(e.1.castLE hQ, p, 1), (m, p, 1), (m, r, 1), (e.2.1.castLE hQ, r, e.2.2)]

/-- The subdivision of the whole occurrence list, by position. -/
private def subEdgesGo {n q : ℕ} (Q : ℕ) (hQ : n ≤ n + Q) :
    ∀ (i : ℕ) (l : List (Fin n × Fin n × Equiv.Perm (Fin q))),
      i + l.length = Q → List (Fin (n + Q) × Fin (Q + Q) × Equiv.Perm (Fin q))
  | i, [], _ => []
  | i, e :: rest, h =>
      have h' : i + (rest.length + 1) = Q := by simpa using h
      subQuad' hQ e ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ ++
        subEdgesGo Q hQ (i + 1) rest (by omega)

/-- Subdivided edge list of an occurrence list. -/
private def subEdges {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) :
    List (Fin (n + es.length) × Fin (es.length + es.length) × Equiv.Perm (Fin q)) :=
  subEdgesGo es.length (by omega) 0 es (Nat.zero_add es.length)

/-- Per-occurrence soundness: the four gadget edges cannot all be satisfied
unless the original edge is (in the flipped, char-2 sense). -/
theorem subQuad'_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    {u : Fin s → ZMod 2} (hu : ∀ j, c (e.2.2 j) = c j + u)
    (m : Fin (n + Q)) (p r : Fin (Q + Q))
    (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE hQ) = b x) :
    (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 + (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
  classical
  by_cases hbv : b e.2.1 = e.2.2 (b e.1)
  · have hlen : (subQuad' hQ e m p r).length = 4 := by simp [subQuad']
    have hle : (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤ (subQuad' hQ e m p r).length :=
      List.countP_le_length
    rw [hlen] at hle
    rw [if_pos (by simp [hbv])]
    omega
  · rw [if_neg (by simp [hbv])]
    by_contra hgt
    push_neg at hgt
    have hlen : (subQuad' hQ e m p r).length = 4 := by simp [subQuad']
    have hcount : (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) = 4 := by
      have hle := List.countP_le_length
        (p := fun E => decide (G' E.2.1 = E.2.2 (F E.1))) (l := subQuad' hQ e m p r)
      rw [hlen] at hle
      omega
    have hall := (List.countP_eq_length.mp hcount)
    have hC1 : G' r = e.2.2 (F (e.2.1.castLE hQ)) := by
      have h := hall (e.2.1.castLE hQ, r, e.2.2) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC2 : G' r = F m := by
      have h := hall (m, r, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC3 : G' p = F m := by
      have h := hall (m, p, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hC4 : G' p = F (e.1.castLE hQ) := by
      have h := hall (e.1.castLE hQ, p, (1 : Equiv.Perm (Fin q))) (by
        simp [subQuad'])
      exact of_decide_eq_true h
    have hchain : b e.1 = e.2.2 (b e.2.1) := by
      rw [← hb e.2.1, ← hb e.1]
      rw [← hC4, hC3, ← hC2, hC1]
    have hflip : decide (b e.1 = e.2.2 (b e.2.1)) = decide (b e.2.1 = e.2.2 (b e.1)) :=
      char2_flip c hu (b e.2.1) (b e.1)
    rw [decide_eq_true hchain] at hflip
    exact hbv (by simpa using hflip.symm)

/-- Soundness transfer for the whole subdivision: every coloring of the
subdivided edges satisfies at most `3Q` plus the original count. -/
theorem subEdgesGo_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q)
    (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE hQ) = b x)
    (i : ℕ) (subList : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (htrans : ∀ e ∈ subList, ∃ u, ∀ j, c (e.2.2 j) = c j + u)
    (hsub : i + subList.length = Q) :
    (subEdgesGo Q hQ i subList hsub).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 * subList.length + subList.countP
        (fun e => decide (b e.2.1 = e.2.2 (b e.1))) := by
  induction subList generalizing i with
  | nil =>
      have hnil : subEdgesGo Q hQ i [] hsub = [] := rfl
      rw [hnil, List.countP_nil, List.countP_nil, List.length_nil]
  | cons e rest ih =>
      have hsub' : i + (rest.length + 1) = Q := by simpa using hsub
      have hrw : subEdgesGo Q hQ i (e :: rest) hsub =
          subQuad' hQ e ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ ++
            subEdgesGo Q hQ (i + 1) rest (by omega) := rfl
      rw [hrw, List.countP_append]
      obtain ⟨u, hu⟩ := htrans e (List.Mem.head _)
      have hquad := subQuad'_count_le c hQ e hu
        ⟨n + i, by omega⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩ F G' b hb
      have hrest := ih (i + 1) (fun e' he' => htrans e' (List.Mem.tail _ he'))
        (by omega)
      have hcount : (e :: rest).countP (fun e' => decide (b e'.2.1 = e'.2.2 (b e'.1))) =
          rest.countP (fun e' => decide (b e'.2.1 = e'.2.2 (b e'.1))) +
            (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
        rw [List.countP_cons]
      rw [hcount]
      omega

/-- Extension of an original coloring to the subdivided left vertices:
originals keep their value, middles take the source's value. -/
private def extF {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) (b : Fin n → Fin q)
    (x : Fin (n + es.length)) : Fin q :=
  Fin.addCases b (fun i => b es[i].1) x

/-- Extension of an original coloring to the subdivided right vertices:
`p`-auxiliaries take the source's value, `r`-auxiliaries the pushed target value. -/
private def extG {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q))) (b : Fin n → Fin q)
    (y : Fin (es.length + es.length)) : Fin q :=
  Fin.addCases (fun i => b es[i].1) (fun i => es[i].2.2 (b es[i].2.1)) y

theorem extF_orig {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (x : Fin n) :
    extF es b (x.castLE (by omega : n ≤ n + es.length)) = b x := by
  simp [extF, Fin.addCases, Fin.castLE, Fin.castLT]

theorem extF_mid {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extF es b (Fin.natAdd n i) = b es[i].1 := by
  simp [extF, Fin.addCases, Fin.natAdd]

theorem extG_left {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extG es b (Fin.castAdd es.length i) = b es[i].1 := by
  simp [extG, Fin.addCases, Fin.castAdd, Fin.castLE, Fin.castLT]

theorem extG_right {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (b : Fin n → Fin q) (i : Fin es.length) :
    extG es b (Fin.natAdd es.length i) = es[i].2.2 (b es[i].2.1) := by
  simp [extG, Fin.addCases, Fin.natAdd]

/-- Per-occurrence exact count for the extension coloring. -/
theorem subQuad'_count_eq {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    {Q : ℕ} (hQ : n ≤ n + Q) (e : Fin n × Fin n × Equiv.Perm (Fin q))
    {u : Fin s → ZMod 2} (hu : ∀ j, c (e.2.2 j) = c j + u)
    (m : Fin (n + Q)) (p r : Fin (Q + Q))
    (b : Fin n → Fin q) (F : Fin (n + Q) → Fin q) (G' : Fin (Q + Q) → Fin q)
    (hF : F (e.1.castLE hQ) = b e.1 ∧ F m = b e.1 ∧ F (e.2.1.castLE hQ) = b e.2.1)
    (hG : G' p = b e.1 ∧ G' r = e.2.2 (b e.2.1)) :
    (subQuad' hQ e m p r).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) =
      3 + (if decide (b e.2.1 = e.2.2 (b e.1)) then 1 else 0) := by
  classical
  have hpf : e.2.2 (b e.2.1) = b e.1 → b e.2.1 = e.2.2 (b e.1) := by
    intro h
    have h1 : c (b e.1) = c (b e.2.1) + u := by rw [← hu (b e.2.1), h]
    have h2 : c (e.2.2 (b e.1)) = c (b e.2.1) := by
      rw [hu (b e.1), h1, add_assoc, vec_add_self, add_zero]
    exact (c.injective h2).symm
  have hpr : b e.2.1 = e.2.2 (b e.1) → e.2.2 (b e.2.1) = b e.1 := by
    intro h
    have h1 : c (b e.2.1) = c (b e.1) + u := by rw [← hu (b e.1), h]
    have h2 : c (e.2.2 (b e.2.1)) = c (b e.1) := by
      rw [hu (b e.2.1), h1, add_assoc, vec_add_self, add_zero]
    exact c.injective h2
  simp only [subQuad', List.countP_cons, List.countP_nil, Equiv.Perm.coe_one, id_eq,
    hG.1, hG.2, hF.1, hF.2.1, hF.2.2]
  by_cases hI3 : e.2.2 (b e.2.1) = b e.1
  · by_cases hS : b e.2.1 = e.2.2 (b e.1)
    · simp_all
    · exact absurd (hpf hI3) hS
  · by_cases hS : b e.2.1 = e.2.2 (b e.1)
    · exact absurd (hpr hS) hI3
    · simp_all


/-! ## The flatMap form of the subdivision (inline-able, no recursion) -/

/-- The subdivision in flatMap form over `Fin`-typed positions. -/
private noncomputable def subEdgesF {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (hQ : n ≤ n + es.length) :
    List (Fin (n + es.length) × Fin (es.length + es.length) × Equiv.Perm (Fin q)) :=
  (Finset.univ.toList (α := Fin es.length)).flatMap fun i =>
    subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
      ⟨es.length + i.val, by omega⟩

/-- Summing a per-position indicator over `Fin es.length` is `countP`. -/
theorem sum_fin_indicator_eq_countP_get {NL NR q : ℕ}
    (es : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (p : Fin NL × Fin NR × Equiv.Perm (Fin q) → Bool) :
    ∑ i : Fin es.length, (if p es[i] then (1 : ℕ) else 0) = es.countP p := by
  induction es with
  | nil => simp
  | cons e rest ih =>
      show ∑ i : Fin (rest.length + 1), (if p (e :: rest)[i] then (1 : ℕ) else 0) = _
      rw [Fin.sum_univ_succ (f := fun i : Fin (rest.length + 1) =>
        if p (e :: rest)[i] then (1 : ℕ) else 0)]
      have h0 : (e :: rest)[(0 : Fin (rest.length + 1))] = e := rfl
      have hidx : ∀ i : Fin rest.length, (e :: rest)[i.succ] = rest[i] := by
        intro i; simp [Fin.val_succ]
      rw [h0, Finset.sum_congr rfl (fun i _ => by rw [hidx i]), ih, List.countP_cons]
      by_cases hp : p e = true
      · simp only [hp, if_true]
        omega
      · simp only [hp, Bool.not_eq_true] at *
        omega

/-- Soundness transfer, flatMap form. -/
theorem subEdgesF_count_le {n q s : ℕ} (c : Fin q ≃ (Fin s → ZMod 2))
    (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (htrans : ∀ e ∈ es, ∃ u, ∀ j, c (e.2.2 j) = c j + u)
    (F : Fin (n + es.length) → Fin q) (G' : Fin (es.length + es.length) → Fin q)
    (b : Fin n → Fin q) (hb : ∀ x : Fin n, F (x.castLE (by omega)) = b x) :
    (subEdgesF es (by omega)).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) ≤
      3 * es.length + es.countP
        (fun e => decide (b e.2.1 = e.2.2 (b e.1))) := by
  classical
  rw [subEdgesF, countP_flatMap]
  have hper : ∀ i : Fin es.length,
      ((subQuad' (by omega : n ≤ n + es.length) (es[i])
          ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1)))) ≤
      3 + (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) := by
    intro i
    obtain ⟨u, hu⟩ := htrans es[i] (List.getElem_mem i.isLt)
    exact subQuad'_count_le c (by omega : n ≤ n + es.length) (es[i]) hu
      ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩ F G' b
      (fun x => hb x)
  -- convert the list sum to a Finset sum
  have hsum : ((Finset.univ.toList (α := Fin es.length)).map
      (fun i => (subQuad' (by omega : n ≤ n + es.length) (es[i])
        ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))))).sum =
      ∑ i : Fin es.length, (subQuad' (by omega : n ≤ n + es.length) (es[i])
        ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩ ⟨es.length + i.val, by omega⟩).countP
        (fun E => decide (G' E.2.1 = E.2.2 (F E.1))) := by
    simp [Finset.toList, List.sum_ofFn]
  rw [hsum]
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin es.length)))
    (fun i _ => hper i)
  have hsplit : ∑ i : Fin es.length,
      (3 + (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0)) =
      3 * es.length + ∑ i : Fin es.length,
        (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ac_rfl
  rw [hsplit] at hle
  have hsum2 : ∑ i : Fin es.length,
      (if decide (b es[i].2.1 = es[i].2.2 (b es[i].1)) then 1 else 0) =
      es.countP (fun e => decide (b e.2.1 = e.2.2 (b e.1))) :=
    sum_fin_indicator_eq_countP_get es
      (fun e => decide (b e.2.1 = e.2.2 (b e.1)))
  rw [hsum2] at hle
  exact hle

theorem sum_countP_at_eq_length {NL NR q : ℕ}
    (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q))) :
    ∑ p : Fin NL × Fin NR,
        E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) = E.length := by
  induction E with
  | nil => simp
  | cons e E' ih =>
      have hsingle : ∑ p : Fin NL × Fin NR,
          (if decide (e.1 = p.1 ∧ e.2.1 = p.2) = true then (1 : ℕ) else 0) = 1 := by
        refine (Finset.sum_eq_single (e.1, e.2.1) (fun b _ hb => ?_)
          (fun hcon => absurd (Finset.mem_univ _) hcon)).trans ?_
        · rw [if_neg]
          by_contra hcon
          have hp := of_decide_eq_true hcon
          exact hb (by rw [hp.1, hp.2])
        · simp
      simp only [List.countP_cons]
      rw [Finset.sum_add_distrib, ih, hsingle, List.length_cons]

theorem raw_grouping {NL NR q : ℕ} (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hnodup : (E.map fun e => (e.1, e.2.1)).Nodup)
    (f : Fin NL → Fin q) (g : Fin NR → Fin q) :
    ∑ p : Fin NL × Fin NR,
        (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) *
          (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
            then 1 else 0) : ℕ) =
      E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) := by
  classical
  have hwit : ∀ i : Fin E.length,
      (if decide (∃ e ∈ E, e.1 = E[i].1 ∧ e.2.1 = E[i].2.1 ∧
          g E[i].2.1 = e.2.2 (f E[i].1)) then 1 else 0) =
      (if decide (g E[i].2.1 = E[i].2.2 (f E[i].1)) then 1 else 0) := by
    intro i
    by_cases hsat : g E[i].2.1 = E[i].2.2 (f E[i].1)
    · rw [if_pos (decide_eq_true hsat), if_pos (decide_eq_true
        ⟨E[i], List.getElem_mem i.isLt, rfl, rfl, hsat⟩)]
    · have hnsat : ¬(decide (g E[i].2.1 = E[i].2.2 (f E[i].1)) = true) := by
        simp only [decide_eq_true_eq]
        exact hsat
      rw [if_neg hnsat]
      by_cases hex : ∃ e ∈ E, e.1 = E[i].1 ∧ e.2.1 = E[i].2.1 ∧
          g E[i].2.1 = e.2.2 (f E[i].1)
      · obtain ⟨e, he, h1, h2, h3⟩ := hex
        have hep : e = E[i] :=
          eq_of_nodup_map (fun e => (e.1, e.2.1)) E e E[i] hnodup he
            (List.getElem_mem i.isLt) (by rw [h1, h2])
        exact False.elim (absurd (hep ▸ h3) hsat)
      · rw [if_neg (by
          simp only [decide_eq_true_eq]
          exact hex)]
  have hpair : ∀ p : Fin NL × Fin NR,
      E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) =
      ∑ i : Fin E.length,
        (if decide (E[i].1 = p.1 ∧ E[i].2.1 = p.2) then 1 else 0) :=
    fun p => (sum_fin_indicator_eq_countP_get E
      (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2))).symm
  rw [Finset.sum_congr rfl (fun p _ => by rw [hpair p, Finset.sum_mul]),
    Finset.sum_comm,
    (sum_fin_indicator_eq_countP_get E
      (fun e => decide (g e.2.1 = e.2.2 (f e.1)))).symm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine (Finset.sum_eq_single (E[i].1, E[i].2.1)
    (fun b _ hb => ?_) (fun hcon => absurd (Finset.mem_univ _) hcon)).trans ?_
  · have hnb : ¬(decide (E[i].1 = b.1 ∧ E[i].2.1 = b.2) = true) := by
      intro hcon
      have hp := of_decide_eq_true hcon
      exact hb (by rw [hp.1, hp.2])
    rw [if_neg hnb]
    simp
  · rw [if_pos (decide_eq_true (⟨rfl, rfl⟩ : E[i].1 = E[i].1 ∧ E[i].2.1 = E[i].2.1)),
      one_mul, hwit i]

theorem countP_point_le_one {α β : Type} [DecidableEq β] (l : List α) (f : α → β)
    (hnd : (l.map f).Nodup) (x : β) :
    l.countP (fun a => decide (f a = x)) ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.countP_cons]
      by_cases h : f a = x
      · have h0 : rest.countP (fun b => decide (f b = x)) = 0 := by
          rcases Nat.eq_zero_or_pos (rest.countP (fun b => decide (f b = x))) with h1 | h1
          · exact h1
          · obtain ⟨b, hb, hb'⟩ := List.countP_pos_iff.mp h1
            have hbf : f b = f a := (of_decide_eq_true hb').trans h.symm
            have hfa : f a ∈ rest.map f := by rw [← hbf]; exact List.mem_map_of_mem hb
            exact False.elim ((List.nodup_cons.mp hnd).1 hfa)
        rw [if_pos (by simp [h])]
        omega
      · rw [if_neg (by simp [h])]
        exact le_trans (ih (List.nodup_cons.mp hnd).2) le_rfl

theorem subQuad'_pair_nodup {n q Q : ℕ} (hQ : n ≤ n + Q)
    (e : Fin n × Fin n × Equiv.Perm (Fin q)) (i : ℕ) (hi : i < Q)
    (hm : (n + i : ℕ) < n + Q) :
    ((subQuad' hQ e ⟨n + i, hm⟩ ⟨i, by omega⟩ ⟨Q + i, by omega⟩).map
      fun E => (E.1, E.2.1)).Nodup := by
  have hu : (e.1.castLE hQ : Fin (n + Q)) ≠ ⟨n + i, hm⟩ := by
    intro hcon
    have hval : (e.1.castLE hQ : Fin (n + Q)).val = (⟨n + i, hm⟩ : Fin (n + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk, Fin.castLE] at hval
    omega
  have hv : (e.2.1.castLE hQ : Fin (n + Q)) ≠ ⟨n + i, hm⟩ := by
    intro hcon
    have hval : (e.2.1.castLE hQ : Fin (n + Q)).val = (⟨n + i, hm⟩ : Fin (n + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk, Fin.castLE] at hval
    omega
  have hpr : (⟨i, by omega⟩ : Fin (Q + Q)) ≠ ⟨Q + i, by omega⟩ := by
    intro hcon
    have hval : (⟨i, by omega⟩ : Fin (Q + Q)).val = (⟨Q + i, by omega⟩ : Fin (Q + Q)).val :=
      congrArg Fin.val hcon
    simp only [Fin.val_mk] at hval
    omega
  simp only [subQuad', List.map_cons, List.nodup_cons]
  simp_all
  exact fun h => hv h.symm

theorem subEdgesF_countP_at_le_one {n q : ℕ} (es : List (Fin n × Fin n × Equiv.Perm (Fin q)))
    (hne : es ≠ []) (hQ : n ≤ n + es.length)
    (x : Fin (n + es.length)) (y : Fin (es.length + es.length)) :
    (subEdgesF es hQ).countP (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1 := by
  classical
  have hQ1 : 1 ≤ es.length := List.length_pos_of_ne_nil hne
  have hle : ∀ i : Fin es.length,
      (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1 := by
    intro i
    have hpred : (fun e : Fin (n + es.length) × Fin (es.length + es.length) ×
          Equiv.Perm (Fin q) => decide (e.1 = x ∧ e.2.1 = y)) =
        (fun e : Fin (n + es.length) × Fin (es.length + es.length) ×
          Equiv.Perm (Fin q) => decide ((e.1, e.2.1) = (x, y))) := by
      funext e
      by_cases h1 : e.1 = x ∧ e.2.1 = y
      · simp [h1, Prod.ext_iff]
      · simp [h1, Prod.ext_iff]
    rw [hpred]
    exact countP_point_le_one (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩) (fun e => (e.1, e.2.1))
      (subQuad'_pair_nodup hQ (es[i]) i.val i.isLt (by omega)) (x, y)
  have hdet : ∀ i : Fin es.length,
      (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≠ 0 →
      i.val = y.val ∨ es.length + i.val = y.val := by
    intro i hpos
    obtain ⟨a, ha, ha'⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    simp only [subQuad', List.mem_cons] at ha
    rcases ha with rfl | rfl | rfl | (rfl | hnil)
    · exact Or.inl (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inl (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inr (congrArg Fin.val (of_decide_eq_true ha').2)
    · exact Or.inr (congrArg Fin.val (of_decide_eq_true ha').2)
    · simp at hnil
  rw [subEdgesF, countP_flatMap]
  have hsum : ((Finset.univ.toList (α := Fin es.length)).map
      (fun i => (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)))).sum =
      ∑ i : Fin es.length, (subQuad' hQ (es[i]) ⟨n + i.val, by omega⟩ ⟨i.val, by omega⟩
        ⟨es.length + i.val, by omega⟩).countP
        (fun e => decide (e.1 = x ∧ e.2.1 = y)) := by
    simp [Finset.toList, List.sum_ofFn]
  rw [hsum]
  by_cases hy : y.val < es.length
  · let iy : Fin es.length := ⟨y.val, hy⟩
    have hzero : ∀ b : Fin es.length, b ≠ iy →
        (subQuad' hQ (es[b]) ⟨n + b.val, by omega⟩ ⟨b.val, by omega⟩
          ⟨es.length + b.val, by omega⟩).countP
          (fun e => decide (e.1 = x ∧ e.2.1 = y)) = 0 := by
      intro b hb
      by_contra hpos
      rcases hdet b hpos with h | h
      · have hiy : iy.val = y.val := rfl
        exact hb (Fin.ext (h.trans hiy.symm))
      · omega
    rw [Finset.sum_eq_single iy (fun b _ hb => hzero b hb)
      (fun hcon => absurd (Finset.mem_univ _) hcon)]
    exact hle iy
  · have hyQ : es.length ≤ y.val := by omega
    let iy : Fin es.length := ⟨y.val - es.length, by omega⟩
    have hzero : ∀ b : Fin es.length, b ≠ iy →
        (subQuad' hQ (es[b]) ⟨n + b.val, by omega⟩ ⟨b.val, by omega⟩
          ⟨es.length + b.val, by omega⟩).countP
          (fun e => decide (e.1 = x ∧ e.2.1 = y)) = 0 := by
      intro b hb
      by_contra hpos
      rcases hdet b hpos with h | h
      · omega
      · have hiy : iy.val = y.val - es.length := rfl
        have hbeq : b.val = iy.val := by omega
        exact hb (Fin.ext hbeq)
    rw [Finset.sum_eq_single iy (fun b _ hb => hzero b hb)
      (fun hcon => absurd (Finset.mem_univ _) hcon)]
    exact hle iy

/-- Bridge between `count` on a mapped list and `countP` on the source. -/
theorem count_map_bridge {α β : Type} [DecidableEq β] (l : List α) (f : α → β) (a : β) :
    List.count a (l.map f) = l.countP (fun x => decide (f x = a)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.count_cons, List.countP_cons, ih]
      by_cases h : f x = a
      · simp [h]
      · have hne : (f x == a) = false := by
          simp [Bool.eq_false_iff, h]
        rw [if_neg (by simp [hne]), if_neg (by simp [h])]

/-- Length of a filtered list is the count. -/
theorem length_filter_eq_countP {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      by_cases h : p x = true
      · rw [List.filter_cons, if_pos h, List.countP_cons, if_pos h]
        simp
        omega
      · rw [List.filter_cons, if_neg h, List.countP_cons, if_neg (by simp [h])]
        omega

/-- All members of a list of length at most one are equal. -/
theorem eq_of_mem_length_le_one {α : Type} (l : List α) (h : l.length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  match l with
  | [] => cases hx
  | [z] =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · cases hy'
      · cases hx'
  | z :: w :: rest =>
      exfalso
      have h2 : 2 ≤ (z :: w :: rest).length := by simp
      omega

/-- The pair map of a list with at most one edge per ordered pair is Nodup. -/
theorem nodup_map_pair_of_countP {NL NR q : ℕ}
    (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hle : ∀ (x : Fin NL) (y : Fin NR),
      E.countP (fun e => decide (e.1 = x ∧ e.2.1 = y)) ≤ 1) :
    (E.map fun e => (e.1, e.2.1)).Nodup := by
  induction E with
  | nil => simp
  | cons e rest ih =>
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        obtain ⟨e', hr, hp⟩ := List.mem_map.mp hmem
        have hpred_e : decide (e.1 = e.1 ∧ e.2.1 = e.2.1) = true := by
          simp
        have hpred_e' : decide (e'.1 = e.1 ∧ e'.2.1 = e.2.1) = true := by
          simp only [decide_eq_true_eq]
          exact Prod.ext_iff.mp hp
        have h1 : 1 ≤ rest.countP (fun e'' => decide (e''.1 = e.1 ∧ e''.2.1 = e.2.1)) := by
          have hpos : 0 < rest.countP (fun e'' => decide (e''.1 = e.1 ∧ e''.2.1 = e.2.1)) :=
            List.countP_pos_iff.mpr ⟨e', hr, hpred_e'⟩
          omega
        have hcount := hle e.1 e.2.1
        rw [List.countP_cons, if_pos hpred_e] at hcount
        omega
      · exact ih (fun x y => by
          have := hle x y
          rw [List.countP_cons] at this
          omega)

/-- Real version of the grouping: the weighted pair sum equals the fraction. -/
theorem raw_grouping_real {NL NR q : ℕ} (E : List (Fin NL × Fin NR × Equiv.Perm (Fin q)))
    (hnodup : (E.map fun e => (e.1, e.2.1)).Nodup)
    (f : Fin NL → Fin q) (g : Fin NR → Fin q) (c : ℝ) :
    ∑ p : Fin NL × Fin NR,
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) / c) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0)
    = (E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) : ℝ) / c := by
    have hterm : ∀ p : Fin NL × Fin NR,
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) / c) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0)
        = (((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) *
            (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
              then 1 else 0) : ℕ)) : ℝ) / c := by
      intro p
      by_cases hp : decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧
          g p.2 = e.2.2 (f p.1)) = true
      · rw [if_pos (by simpa using hp), if_pos (by simpa using hp)]
        push_cast
        ring
      · rw [if_neg (by simpa using hp), if_neg (by simpa using hp)]
        push_cast
        ring
    rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_div, ← Nat.cast_sum]
    congr 1
    exact Nat.cast_inj.mpr (raw_grouping E hnodup f g)

end Helpers

open Helpers

/-- Dinur-Steurer parallel repetition for projection games, raw form. -/
def H1 : Prop :=
  ∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    [Nonempty A₁] [Nonempty A₂] (w : Q₁ × Q₂ → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool)
    (hproj : ∀ x y a b b', acc x y a b = true → acc x y a b' = true → b = b')
    (t : ℕ),
    (∀ (f : Q₁ → A₁) (g : Q₂ → A₂),
      ∑ p, w p * (if acc p.1 p.2 (f p.1) (g p.2) then (1 : ℝ) else 0) ≤ 1 - 1 / 800) →
    ∀ (fs : (Fin t → Q₁) → (Fin t → A₁)) (gs : (Fin t → Q₂) → (Fin t → A₂)),
      ∑ X, ∑ Y, (∏ i, w (X i, Y i)) *
        (if ∀ i, acc (X i) (Y i) (fs X i) (gs Y i) then (1 : ℝ) else 0) ≤
        (1 - 1 / 10240000) ^ t

/-- The constructive amplification, consuming the raw repetition bound. -/
def H2 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
  ∃ (d : ℚ) (t : ℕ), 0 < d ∧ 0 < t ∧ (1 - 1 / 10240000 : ℝ) ^ t ≤ ε ∧
  ∀ (q s : ℕ), 2 ≤ q → 1 ≤ s → ∀ c : Fin q ≃ (Fin s → ZMod 2),
  ∃ (k : ℕ) (g : {G : (n : ℕ) × {es : List (Fin n × Fin n × Equiv.Perm (Fin q)) // es ≠ []} //
      ∀ e ∈ G.2.val, ∃ v, ∀ i, c (e.2.2 i) = c i + v} →
      Instance k),
    PolyTime
      (fun z => ([z.val.1, q, z.val.2.val.length] ++ z.val.2.val.flatMap fun e =>
        [e.1.val, e.2.1.val] ++ (List.finRange q).map fun i => (e.2.2 i).val).flatMap
        unary)
      Instance.bits g ∧
    (∀ z, (∃ a : Fin z.val.1 → Fin q, 1 - (d : ℝ) ≤ (z.val.2.val.countP
          (fun e => decide (a e.2.1 = e.2.2 (a e.1))) : ℝ) / z.val.2.val.length) →
      ∃ a, 1 - δ ≤ (g z).fraction a) ∧
    (∀ z, ∀ (E : List (Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length) × Equiv.Perm (Fin q)))
        (hE : E = (Finset.univ.toList ).flatMap
          fun (i : Fin z.val.2.val.length) =>
            [(z.val.2.val[i].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.castAdd z.val.2.val.length i, 1),
             (Fin.natAdd z.val.1 i, Fin.castAdd z.val.2.val.length i, 1),
             (Fin.natAdd z.val.1 i, Fin.natAdd z.val.2.val.length i, 1),
             (z.val.2.val[i].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.natAdd z.val.2.val.length i, z.val.2.val[i].2.2)]),
      (∀ (fs : (Fin t → Fin (z.val.1 + z.val.2.val.length)) → (Fin t → Fin q))
           (gs : (Fin t → Fin (z.val.2.val.length + z.val.2.val.length)) →
             (Fin t → Fin q)),
        ∑ X, ∑ Y, (∏ i, (E.countP
              (fun e => decide (e.1 = X i ∧ e.2.1 = Y i)) : ℝ) /
            (4 * z.val.2.val.length)) *
          (if ∀ i, decide (∃ e ∈ E, e.1 = X i ∧ e.2.1 = Y i ∧
              gs Y i = e.2.2 (fs X i)) then (1 : ℝ) else 0) ≤
            (1 - 1 / 10240000) ^ t) →
      ∀ a, (g z).fraction a ≤ ε)



set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 eps del heps heps' hdel hdel'
  obtain ⟨d, t, hd, ht, hrate, hcon⟩ := h2 eps del heps heps' hdel hdel'
  refine ⟨d, hd, fun q s hq hs c => ?_⟩
  obtain ⟨k, g, hpoly, hcomp, hsound⟩ := hcon q s hq hs c
  refine ⟨k, g, hpoly, fun z => ⟨fun hc => hcomp z hc, fun hsnd => ?_⟩⟩
  classical
  have hQ1 : 1 ≤ z.val.2.val.length := List.length_pos_of_ne_nil z.val.2.property
  set E : List (Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length) × Equiv.Perm (Fin q)) :=
    (Finset.univ.toList (α := Fin z.val.2.val.length)).flatMap
      fun (i : Fin z.val.2.val.length) =>
        [(z.val.2.val[i].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
          Fin.castAdd z.val.2.val.length i, 1),
         (Fin.natAdd z.val.1 i, Fin.castAdd z.val.2.val.length i, 1),
         (Fin.natAdd z.val.1 i, Fin.natAdd z.val.2.val.length i, 1),
         (z.val.2.val[i].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
          Fin.natAdd z.val.2.val.length i, z.val.2.val[i].2.2)] with hE
  have hw0 : ∀ p : Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length),
      0 ≤ (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
        (4 * z.val.2.val.length) := by
    intro p
    positivity
  have hw1 : ∑ p : Fin (z.val.1 + z.val.2.val.length) ×
      Fin (z.val.2.val.length + z.val.2.val.length),
      (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
        (4 * z.val.2.val.length) = 1 := by
    have hlen : E.length = 4 * z.val.2.val.length := by
      rw [hE]
      simp only [List.length_flatMap]
      rw [show (Finset.univ.toList (α := Fin z.val.2.val.length)).map
          (fun a => ((fun (a : Fin z.val.2.val.length) =>
            [(z.val.2.val[a].1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.castAdd z.val.2.val.length a, 1),
             (Fin.natAdd z.val.1 a, Fin.castAdd z.val.2.val.length a, 1),
             (Fin.natAdd z.val.1 a, Fin.natAdd z.val.2.val.length a, 1),
             (z.val.2.val[a].2.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length),
              Fin.natAdd z.val.2.val.length a, z.val.2.val[a].2.2)]) a).length) =
          (Finset.univ.toList (α := Fin z.val.2.val.length)).map (fun _ => 4) from
        List.map_congr_left fun a _ => rfl]
      simp [Finset.toList, List.sum_ofFn]
      omega
    rw [← Finset.sum_div]
    have hsum : ∑ i : Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length),
        (E.countP (fun e => decide (e.1 = i.1 ∧ e.2.1 = i.2)) : ℝ) = (E.length : ℝ) := by
      rw [← Nat.cast_sum]
      exact congrArg _ (sum_countP_at_eq_length E)
    rw [hsum, hlen, Nat.cast_mul, Nat.cast_ofNat]
    refine div_self ?_
    exact_mod_cast (Nat.mul_ne_zero four_ne_zero (Nat.ne_of_gt hQ1))
  have hproj : ∀ (x : Fin (z.val.1 + z.val.2.val.length))
      (y : Fin (z.val.2.val.length + z.val.2.val.length)) (a b b' : Fin q),
      decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b = e.2.2 a) = true →
      decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b' = e.2.2 a) = true → b = b' := by
    have hEconv : E = subEdgesF z.val.2.val
        (Nat.le_add_right z.val.1 z.val.2.val.length) := rfl
    intro x y a b b' hb hb'
    have hle : E.countP (fun e'' => decide (e''.1 = x ∧ e''.2.1 = y)) ≤ 1 := by
      rw [hEconv]
      exact subEdgesF_countP_at_le_one z.val.2.val z.val.2.property
        (Nat.le_add_right z.val.1 z.val.2.val.length) x y
    obtain ⟨e, he, h1, h2, h3⟩ := of_decide_eq_true hb
    obtain ⟨e', he', h1', h2', h3'⟩ := of_decide_eq_true hb'
    have hep : e = e' := by
      refine eq_of_mem_length_le_one (E.filter fun e'' => decide (e''.1 = x ∧ e''.2.1 = y)) ?_
        (List.mem_filter.mpr ⟨he, by simp [h1, h2]⟩) (List.mem_filter.mpr ⟨he', by simp [h1', h2']⟩)
      rw [length_filter_eq_countP]
      exact hle
    rw [← hep] at h3'
    exact h3.trans h3'.symm
  have hbase : ∀ (f : Fin (z.val.1 + z.val.2.val.length) → Fin q)
      (g : Fin (z.val.2.val.length + z.val.2.val.length) → Fin q),
      ∑ p : Fin (z.val.1 + z.val.2.val.length) ×
        Fin (z.val.2.val.length + z.val.2.val.length),
        ((E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
          (4 * z.val.2.val.length)) *
        (if decide (∃ e ∈ E, e.1 = p.1 ∧ e.2.1 = p.2 ∧ g p.2 = e.2.2 (f p.1))
          then (1 : ℝ) else 0) ≤ 1 - 1 / 800 := by
    intro f g
    -- Nodup of the pair map
    have hEnodup : (E.map fun e => (e.1, e.2.1)).Nodup :=
      nodup_map_pair_of_countP E (fun x y => by
        rw [hE]
        exact subEdgesF_countP_at_le_one z.val.2.val z.val.2.property
          (Nat.le_add_right z.val.1 z.val.2.val.length) x y)
    -- apply the real grouping to convert the pair sum into a single countP
    rw [raw_grouping_real E hEnodup f g]
    -- now: countP(E, sat)/(4Q) ≤ 1 - 1/800
    -- equivalently: countP(E, sat) ≤ 4Q * (1 - 1/800)
    have h4Q : (0 : ℝ) < 4 * z.val.2.val.length := by
      have := hQ1
      exact_mod_cast (by omega : (0 : ℕ) < 4 * z.val.2.val.length)
    rw [div_le_iff₀ h4Q, mul_comm]
    -- bound countP(E, sat) ≤ 3Q + orig via the subdivision counting bound
    have hbound : E.countP (fun e => decide (g e.2.1 = e.2.2 (f e.1))) ≤
        3 * z.val.2.val.length + z.val.2.val.countP
          (fun e => decide (f (e.2.1.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length)) = e.2.2
            (f (e.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length))))) := by
      rw [hE]
      exact subEdgesF_count_le c z.val.2.val z.property f g
        (fun x => f (x.castLE (Nat.le_add_right z.val.1 z.val.2.val.length)))
        (fun x => rfl)
    -- the original countP ≤ 99Q/100 from the 99/100 hypothesis
    have horig : (z.val.2.val.countP
        (fun e => decide ((fun x : Fin z.val.1 => f (x.castLE
          (Nat.le_add_right z.val.1 z.val.2.val.length))) e.2.1 = e.2.2
          ((fun x : Fin z.val.1 => f (x.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length))) e.1))) : ℝ) /
        z.val.2.val.length ≤ 99 / 100 :=
      hsnd (fun x : Fin z.val.1 => f (x.castLE
        (Nat.le_add_right z.val.1 z.val.2.val.length)))
    have hQpos : (0 : ℝ) < z.val.2.val.length := by
      exact_mod_cast hQ1
    rw [div_le_iff₀ hQpos] at horig
    -- combine: cast(hbound) gives the ℝ bound
    refine le_trans (Nat.cast_le.mpr hbound) ?_
    -- goal: ↑(3Q + orig) ≤ 4*↑Q * (1 - 1/800)
    -- decompose the cast of the sum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    -- goal: (3:ℝ)*↑Q + ↑(orig) ≤ 4*↑Q * (1 - 1/800)
    -- use horig: ↑(orig) ≤ 99/100 * ↑Q  (after the div_le_iff₀ rewrite)
    -- and: 3*↑Q + 99/100*↑Q = 399/100*↑Q ≤ 4*↑Q*(1-1/800) = 799/200*↑Q
    have h399 : ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length ≤
        4 * z.val.2.val.length * (1 - 1 / 800) := by
      have hQpos : (0 : ℝ) < z.val.2.val.length := by
        exact_mod_cast hQ1
      have hle : ((3:ℝ) + (99:ℝ)/100) ≤ 4 * (1 - 1 / 800) := by norm_num
      calc ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length ≤
          (4 * (1 - 1/800)) * z.val.2.val.length :=
            mul_le_mul_of_nonneg_right hle hQpos.le
      _ = 4 * z.val.2.val.length * (1 - 1/800) := by ring
    -- combine
    calc (3:ℝ) * z.val.2.val.length + ↑(z.val.2.val.countP
          (fun e => decide (f (e.2.1.castLE
            (Nat.le_add_right z.val.1 z.val.2.val.length)) = e.2.2
            (f (e.1.castLE (Nat.le_add_right z.val.1 z.val.2.val.length)))))) ≤
        (3:ℝ) * z.val.2.val.length + (99:ℝ)/100 * z.val.2.val.length := by
          linarith
    _ = ((3:ℝ) + (99:ℝ)/100) * z.val.2.val.length := by ring
    _ ≤ 4 * z.val.2.val.length * (1 - 1 / 800) := h399
  have hrep := @h1 (Fin (z.val.1 + z.val.2.val.length))
    (Fin (z.val.2.val.length + z.val.2.val.length)) (Fin q) (Fin q)
    inferInstance inferInstance inferInstance inferInstance
    (⟨⟨0, by omega⟩⟩ : Nonempty (Fin q)) (⟨⟨0, by omega⟩⟩ : Nonempty (Fin q))
    (fun p => (E.countP (fun e => decide (e.1 = p.1 ∧ e.2.1 = p.2)) : ℝ) /
      (4 * z.val.2.val.length))
    hw0 hw1
    (fun x y a b => decide (∃ e ∈ E, e.1 = x ∧ e.2.1 = y ∧ b = e.2.2 a))
    hproj t hbase
  exact hsound z E rfl hrep

end OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
end

-- ===== pruned port of the OpenAI repetition development (Dinur-Steurer bound) =====
namespace OMAProof.DS
-- ===== name-drift shims (Lean v4.34.1 / newer Mathlib names used by the ported source) =====
namespace OAI

theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (hc : c) : ite c a b = a := if_pos hc
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc

end OAI

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.Basic =====
section
namespace OAI

section

/-!
Finite prerequisites for Holenstein's consistent sampling argument (Lemma 5.2).

`firstAccepted` is an actual bounded rejection sampler on a shared finite list
of proposals. `first_union_common` proves its synchronization property.
The remaining theorems establish the exact overlap/union mass formulas and the
agreement lower bound used to analyze a first accepted shared proposal.

No infinite random process or locally computable embedding is asserted here.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

/-- Return the first proposal accepted by the given test, or report exhaustion. -/
def firstAccepted {σ : Type*} (accept : σ → Bool) : List σ → Option σ
  | [] => none
  | proposal :: rest =>
      if accept proposal then some proposal else firstAccepted accept rest

/-- If the first proposal accepted by either sampler is accepted by both,
the two samplers return exactly that same proposal. -/
theorem first_union_common {σ : Type*} (left right : σ → Bool)
    (proposals : List σ) (proposal : σ)
    (hfirst : firstAccepted (fun s => left s || right s) proposals = some proposal)
    (hleft : left proposal = true) (hright : right proposal = true) :
    firstAccepted left proposals = some proposal ∧
      firstAccepted right proposals = some proposal := by
  induction proposals with
  | nil => simp [firstAccepted] at hfirst
  | cons head tail ih =>
      by_cases hl : left head = true
      · have heq : head = proposal := by
          simpa [firstAccepted, hl] using hfirst
        subst head
        simp [firstAccepted, hleft, hright]
      · by_cases hr : right head = true
        · have heq : head = proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          subst head
          exact False.elim (hl hleft)
        · have htail : firstAccepted (fun s => left s || right s) tail = some proposal := by
            simpa [firstAccepted, hl, hr] using hfirst
          simpa [firstAccepted, hl, hr] using ih htail

noncomputable section FiniteWeights

variable {α : Type*} [Fintype α]

/-- Total variation for real-valued finite mass functions. Distribution
normalization is supplied explicitly in theorems that need it. -/
def totalVariation (p q : α → ℝ) : ℝ := (∑ a, |p a - q a|) / 2

end FiniteWeights

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.FiniteTrialsLemmas =====
section
namespace OAI

section

/-!
Exact finite probability mass of a bounded rejection process.

Each trial independently draws from a finite mass function `w`. Its first
accepted proposal is represented by `some proposal`; exhaustion is `none`.
The recursive definition exposes the one-step probability transition. We prove
normalization, nonnegativity, the exact survival probability, and an exact
agreement-event formula with the finite-truncation error.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ : Type*} [Fintype σ]

def eventMass (w : σ → ℝ) (event : σ → Bool) : ℝ :=
  ∑ s, if event s then w s else 0

theorem eventMass_nonneg (w : σ → ℝ) (event : σ → Bool) (hw : ∀ s, 0 ≤ w s) :
    0 ≤ eventMass w event := by
  apply Finset.sum_nonneg
  intro s _
  split <;> simp_all

theorem eventMass_complement (w : σ → ℝ) (event : σ → Bool)
    (hw : ∑ s, w s = 1) :
    eventMass w event + eventMass w (fun s => !(event s)) = 1 := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  calc
    ∑ s, ((if event s then w s else 0) + (if !event s then w s else 0)) = ∑ s, w s := by
      apply Finset.sum_congr rfl
      intro s _
      cases event s <;> simp
    _ = 1 := hw

def geometricMass (r : ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => 1 + r * geometricMass r n

theorem geometricMass_identity (r : ℝ) (n : Nat) :
    (1 - r) * geometricMass r n = 1 - r ^ n := by
  induction n with
  | zero => simp [geometricMass]
  | succ n ih =>
      simp only [geometricMass, pow_succ]
      calc
        (1 - r) * (1 + r * geometricMass r n) =
            (1 - r) + r * ((1 - r) * geometricMass r n) := by ring
        _ = 1 - r ^ n * r := by rw [ih]; ring

/-- Probability transition for a finite first-acceptance process. A successful
first trial contributes its own mass; a rejected first trial continues with
one fewer trial. -/
def firstHitWeight (w : σ → ℝ) (accept : σ → Bool) : Nat → Option σ → ℝ
  | 0, none => 1
  | 0, some _ => 0
  | n + 1, none => eventMass w (fun s => !(accept s)) * firstHitWeight w accept n none
  | n + 1, some s =>
      (if accept s then w s else 0) +
        eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some s)

theorem firstHitWeight_some (w : σ → ℝ) (accept : σ → Bool) (n : Nat) (s : σ) :
    firstHitWeight w accept n (some s) =
      (if accept s then w s else 0) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  induction n with
  | zero => simp [firstHitWeight, geometricMass]
  | succ n ih =>
      rw [firstHitWeight, geometricMass, ih]
      ring

/-- Probability that the first accepted proposal satisfies an additional test.
For two threshold samplers, take `accept = left || right` and `good = left && right`.
`first_union_common` gives deterministic agreement on this event. -/
def goodFirstMass (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) : ℝ :=
  ∑ s, if good s then firstHitWeight w accept n (some s) else 0

theorem goodFirstMass_eq (w : σ → ℝ) (accept good : σ → Bool) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) *
        geometricMass (eventMass w (fun s => !(accept s))) n := by
  unfold goodFirstMass eventMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [firstHitWeight_some]
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, eventMass]

/-- Exact finite geometric law: the first accepted proposal lies in the good
part with probability (good accepted mass / total accepted mass) times the
probability of seeing any accepted proposal within the trial bound. -/
theorem goodFirstMass_exact (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (ha : eventMass w accept ≠ 0) (n : Nat) :
    goodFirstMass w accept good n =
      eventMass w (fun s => accept s && good s) / eventMass w accept *
        (1 - eventMass w (fun s => !(accept s)) ^ n) := by
  rw [goodFirstMass_eq]
  have hc := eventMass_complement w accept hw
  have hg := geometricMass_identity (eventMass w (fun s => !(accept s))) n
  have hgeom : eventMass w accept *
      geometricMass (eventMass w (fun s => !(accept s))) n =
      1 - eventMass w (fun s => !(accept s)) ^ n := by
    have heq : eventMass w accept = 1 - eventMass w (fun s => !(accept s)) := by linarith
    rw [heq, hg]
  rw [← hgeom]
  field_simp

theorem commonMass_le_acceptMass (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) :
    eventMass w (fun s => accept s && good s) ≤ eventMass w accept := by
  apply Finset.sum_le_sum
  intro s _
  cases ha : accept s <;> cases hg : good s <;> simp [ha, hg, hw s]

/-- A finite truncation loses at most its exhaustion probability in addition
to the conditional bad-first-proposal probability. All quantities are exact
finite sums; the rightmost term is the explicit geometric tail. -/
theorem goodFirstMass_lower_bound (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∀ s, 0 ≤ w s) (hw_sum : ∑ s, w s = 1)
    (ha : 0 < eventMass w accept) (n : Nat) :
    eventMass w (fun s => accept s && good s) / eventMass w accept -
        eventMass w (fun s => !(accept s)) ^ n ≤ goodFirstMass w accept good n := by
  rw [goodFirstMass_exact w accept good hw_sum (ne_of_gt ha) n]
  have hratio : eventMass w (fun s => accept s && good s) / eventMass w accept ≤ 1 := by
    apply (div_le_one ha).2
    exact commonMass_le_acceptMass w accept good hw
  have htail : 0 ≤ eventMass w (fun s => !(accept s)) ^ n :=
    pow_nonneg (eventMass_nonneg w (fun s => !(accept s)) hw) n
  nlinarith

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-! A finite exact replacement for uniform real thresholds. A list of real
thresholds subdivides [0,1]. Each resulting interval is an atom with weight its
length. Every inserted threshold has exactly its stated acceptance mass. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

structure ThresholdInterval where
  lo : ℝ
  hi : ℝ
  valid : lo ≤ hi

def splitPoint (I : ThresholdInterval) (t : ℝ) : ℝ := max I.lo (min t I.hi)

def splitLeft (I : ThresholdInterval) (t : ℝ) : ThresholdInterval :=
  ⟨I.lo, splitPoint I t, le_max_left _ _⟩

def splitRight (I : ThresholdInterval) (t : ℝ) : ThresholdInterval :=
  ⟨splitPoint I t, I.hi, max_le I.valid (min_le_right _ _)⟩

def cutAt (r : ℝ) (I : ThresholdInterval) : Prop := I.hi ≤ r ∨ r ≤ I.lo

def intervalCDF (r : ℝ) (I : ThresholdInterval) : ℝ := min r I.hi - min r I.lo

theorem split_cdf (I : ThresholdInterval) (t r : ℝ) :
    intervalCDF r (splitLeft I t) + intervalCDF r (splitRight I t) = intervalCDF r I := by
  unfold intervalCDF splitLeft splitRight
  ring

theorem accepted_interval_mass (I : ThresholdInterval) (r : ℝ) (hc : cutAt r I) :
    (if I.lo < r then I.hi - I.lo else 0) = intervalCDF r I := by
  by_cases hl : I.lo < r
  · have hu : I.hi ≤ r := hc.resolve_right (not_le_of_gt hl)
    simp [hl, intervalCDF, min_eq_right hu, min_eq_right (le_of_lt hl)]
  · have hr : r ≤ I.lo := le_of_not_gt hl
    simp [hl, intervalCDF, min_eq_left hr, min_eq_left (hr.trans I.valid)]

theorem splitLeft_cut (I : ThresholdInterval) (t : ℝ) : cutAt t (splitLeft I t) := by
  by_cases h : I.lo ≤ t
  · exact Or.inl (max_le h (min_le_left _ _))
  · exact Or.inr (le_of_lt (lt_of_not_ge h))

theorem splitRight_cut (I : ThresholdInterval) (t : ℝ) : cutAt t (splitRight I t) := by
  by_cases h : t ≤ I.hi
  · right
    change t ≤ max I.lo (min t I.hi)
    rw [min_eq_left h]
    exact le_max_right _ _
  · exact Or.inl (le_of_lt (lt_of_not_ge h))

theorem splitLeft_preserves_cut (I : ThresholdInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitLeft I t) := by
  rcases h with h | h
  · exact Or.inl ((max_le I.valid (min_le_right _ _)).trans h)
  · exact Or.inr h

theorem splitRight_preserves_cut (I : ThresholdInterval) (t r : ℝ) (h : cutAt r I) :
    cutAt r (splitRight I t) := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (le_max_left _ _))

def splitAll (t : ℝ) : List ThresholdInterval → List ThresholdInterval
  | [] => []
  | I :: rest => splitLeft I t :: splitRight I t :: splitAll t rest

def unitThresholdInterval : ThresholdInterval := ⟨0, 1, by norm_num⟩

def thresholdPartition : List ℝ → List ThresholdInterval
  | [] => [unitThresholdInterval]
  | t :: rest => splitAll t (thresholdPartition rest)

def sumOnIntervals (f : ThresholdInterval → ℝ) : List ThresholdInterval → ℝ
  | [] => 0
  | I :: rest => f I + sumOnIntervals f rest

theorem sumOn_splitAll (f : ThresholdInterval → ℝ) (t : ℝ)
    (hf : ∀ I, f (splitLeft I t) + f (splitRight I t) = f I)
    (intervals : List ThresholdInterval) :
    sumOnIntervals f (splitAll t intervals) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => rfl
  | cons I rest ih =>
      simp only [splitAll, sumOnIntervals, ih]
      rw [← add_assoc, hf]

theorem partition_sum (f : ThresholdInterval → ℝ)
    (hf : ∀ t I, f (splitLeft I t) + f (splitRight I t) = f I)
    (thresholds : List ℝ) :
    sumOnIntervals f (thresholdPartition thresholds) = f unitThresholdInterval := by
  induction thresholds with
  | nil => simp [thresholdPartition, sumOnIntervals]
  | cons t rest ih =>
      rw [thresholdPartition, sumOn_splitAll f t (hf t), ih]

theorem partition_total_mass (thresholds : List ℝ) :
    sumOnIntervals (fun I => I.hi - I.lo) (thresholdPartition thresholds) = 1 := by
  have h := partition_sum (fun I => I.hi - I.lo)
    (fun t I => by simp only [splitLeft, splitRight]; ring) thresholds
  simpa [unitThresholdInterval] using h

theorem partition_cdf (thresholds : List ℝ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (intervalCDF r) (thresholdPartition thresholds) = r := by
  have h := partition_sum (intervalCDF r) (fun t I => split_cdf I t r) thresholds
  simpa [intervalCDF, unitThresholdInterval, min_eq_left h1, min_eq_right h0] using h

theorem splitAll_new_cuts (intervals : List ThresholdInterval) (t : ℝ) :
    ∀ I ∈ splitAll t intervals, cutAt t I := by
  induction intervals with
  | nil => intro I h; simp [splitAll] at h
  | cons J rest ih =>
      intro I h
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_cut J t
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_cut J t
        · exact ih I h

theorem splitAll_preserves_cuts (intervals : List ThresholdInterval) (t r : ℝ) :
    (∀ I ∈ intervals, cutAt r I) → ∀ I ∈ splitAll t intervals, cutAt r I := by
  induction intervals with
  | nil => intro _ I h; simp [splitAll] at h
  | cons J rest ih =>
      intro hc I h
      have hJ : cutAt r J := hc J (by simp)
      have hrest : ∀ K ∈ rest, cutAt r K := fun K hK => hc K (by simp [hK])
      rcases List.mem_cons.mp h with h | h
      · subst I; exact splitLeft_preserves_cut J t r hJ
      · rcases List.mem_cons.mp h with h | h
        · subst I; exact splitRight_preserves_cut J t r hJ
        · exact ih hrest I h

theorem partition_cuts (thresholds : List ℝ) (r : ℝ) :
    r ∈ thresholds → ∀ I ∈ thresholdPartition thresholds, cutAt r I := by
  induction thresholds with
  | nil => intro hr; simp at hr
  | cons t rest ih =>
      intro hr
      rcases List.mem_cons.mp hr with h | h
      · subst r; exact splitAll_new_cuts (thresholdPartition rest) t
      · exact splitAll_preserves_cuts (thresholdPartition rest) t r (ih h)

theorem sumOnIntervals_congr (f g : ThresholdInterval → ℝ) (intervals : List ThresholdInterval) :
    (∀ I ∈ intervals, f I = g I) → sumOnIntervals f intervals = sumOnIntervals g intervals := by
  induction intervals with
  | nil => intro _; rfl
  | cons J rest ih =>
      intro h
      have hJ := h J (by simp)
      have hr : ∀ I ∈ rest, f I = g I := fun I hI => h I (by simp [hI])
      simp only [sumOnIntervals, hJ, ih hr]

theorem partition_acceptance_mass (thresholds : List ℝ) (r : ℝ)
    (hr : r ∈ thresholds) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    sumOnIntervals (fun I => if I.lo < r then I.hi - I.lo else 0)
      (thresholdPartition thresholds) = r := by
  calc
    _ = sumOnIntervals (intervalCDF r) (thresholdPartition thresholds) :=
      sumOnIntervals_congr _ _ _ (fun I hI =>
        accepted_interval_mass I r (partition_cuts thresholds r hr I hI))
    _ = r := partition_cdf thresholds r h0 h1

theorem sum_interval_get (f : ThresholdInterval → ℝ) (intervals : List ThresholdInterval) :
    (∑ i : Fin intervals.length, f intervals[i]) = sumOnIntervals f intervals := by
  induction intervals with
  | nil => simp [sumOnIntervals]
  | cons I rest ih =>
      simpa [Fin.sum_univ_succ, sumOnIntervals] using congrArg (fun x : ℝ => f I + x) ih

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-!
Connect the rejection sampler's executable list recursion to exact finite
probabilities. `traceAverage` is a finite nested sum over independent proposals;
it introduces no assumed probability law. The main theorem computes the actual
mass of each output of `firstAccepted` under those nested sums.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ : Type*} [Fintype σ]

/-- Expectation over a length-n list of independent proposals with mass `w`.
This is defined directly as a finite nested weighted sum. -/
def traceAverage (w : σ → ℝ) : Nat → (List σ → ℝ) → ℝ
  | 0, observable => observable []
  | n + 1, observable => ∑ s, w s * traceAverage w n (fun tail => observable (s :: tail))

theorem traceAverage_const (w : σ → ℝ) (hw : ∑ s, w s = 1) (n : Nat) (c : ℝ) :
    traceAverage w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [traceAverage, ih, ← Finset.sum_mul, hw]

theorem traceAverage_mono (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (n : Nat)
    (f g : List σ → ℝ) (hfg : ∀ xs, f xs ≤ g xs) :
    traceAverage w n f ≤ traceAverage w n g := by
  induction n generalizing f g with
  | zero => exact hfg []
  | succ n ih =>
      apply Finset.sum_le_sum
      intro s _
      exact mul_le_mul_of_nonneg_left
        (ih (fun tail => f (s :: tail)) (fun tail => g (s :: tail))
          (fun tail => hfg (s :: tail))) (hw s)

theorem traceAverage_sum {ι : Type*} [Fintype ι] (w : σ → ℝ) (n : Nat)
    (f : ι → List σ → ℝ) :
    traceAverage w n (fun xs => ∑ i, f i xs) = ∑ i, traceAverage w n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      simp only [traceAverage]
      simp_rw [ih, Finset.mul_sum]
      exact Finset.sum_comm

variable [DecidableEq σ]

/-- The recursively constructed first-hit distribution is the actual law
of the finite shared-list rejection sampler. -/
theorem firstAccepted_law (w : σ → ℝ) (accept : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) (output : Option σ) :
    traceAverage w n (fun proposals =>
      if firstAccepted accept proposals = output then 1 else 0) =
      firstHitWeight w accept n output := by
  classical
  induction n generalizing output with
  | zero => cases output <;> simp [traceAverage, firstAccepted, firstHitWeight]
  | succ n ih =>
      have hstep : traceAverage w (n + 1) (fun proposals =>
          if firstAccepted accept proposals = output then 1 else 0) =
          ∑ s, w s * (if accept s then (if some s = output then 1 else 0)
            else firstHitWeight w accept n output) := by
        unfold traceAverage
        apply Finset.sum_congr rfl
        intro s _
        congr 1
        by_cases hs : accept s = true
        · simp [firstAccepted, hs, traceAverage_const w hw]
        · simpa [firstAccepted, hs] using ih output
      rw [hstep]
      cases output with
      | none =>
          simp only [Option.some_ne_none, ite_false, firstHitWeight]
          rw [eventMass, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s _
          cases accept s <;> simp
      | some t =>
          simp only [Option.some.injEq, firstHitWeight]
          calc
            ∑ s, w s * (if accept s then (if s = t then 1 else 0)
                else firstHitWeight w accept n (some t)) =
              ∑ s, ((if s = t then (if accept s then w s else 0) else 0) +
                (if !(accept s) then w s else 0) * firstHitWeight w accept n (some t)) := by
                  apply Finset.sum_congr rfl
                  intro s _
                  by_cases he : s = t
                  · subst s
                    by_cases hs : accept t = true <;> simp [hs]
                  · by_cases hs : accept s = true <;> simp [hs, he]
            _ = (if accept t then w t else 0) +
                eventMass w (fun s => !(accept s)) * firstHitWeight w accept n (some t) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                  simp [eventMass]

/-- Indicator of the first accepted proposal passing a second test. -/
def goodFirstIndicator (accept good : σ → Bool) (proposals : List σ) : ℝ :=
  match firstAccepted accept proposals with
  | none => 0
  | some s => if good s then 1 else 0

theorem goodFirstIndicator_expansion (accept good : σ → Bool) (proposals : List σ) :
    goodFirstIndicator accept good proposals =
      ∑ s, if good s then (if firstAccepted accept proposals = some s then 1 else 0) else 0 := by
  classical
  cases h : firstAccepted accept proposals with
  | none => simp [goodFirstIndicator, h]
  | some t =>
      simp only [goodFirstIndicator, h, Option.some.injEq]
      calc
        (if good t then (1 : ℝ) else 0) =
            ∑ s, if t = s then (if good s then (1 : ℝ) else 0) else 0 := by simp
        _ = ∑ s, if good s then (if t = s then (1 : ℝ) else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hg : good s = true <;> by_cases ht : t = s <;> simp [hg, ht]

/-- Exact good-event probability of the actual bounded sampler. -/
theorem goodFirstIndicator_law (w : σ → ℝ) (accept good : σ → Bool)
    (hw : ∑ s, w s = 1) (n : Nat) :
    traceAverage w n (goodFirstIndicator accept good) = goodFirstMass w accept good n := by
  classical
  change traceAverage w n (fun xs => goodFirstIndicator accept good xs) = _
  simp_rw [goodFirstIndicator_expansion]
  rw [traceAverage_sum]
  unfold goodFirstMass
  apply Finset.sum_congr rfl
  intro s _
  by_cases hg : good s = true
  · simpa [hg] using firstAccepted_law w accept hw n (some s)
  · simp [hg, traceAverage_const w hw]

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

section

/-!
Finite two-player games with actual joint question distributions.

An answer function receives only its own player's question. In a repeated game,
that question is the entire tuple, so a repeated strategy need not act separately
on coordinates. The predicate may reject invalid answers depending on questions.
All probabilities below are actual finite sums of real weights.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

structure FiniteDistribution (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1

namespace FiniteDistribution

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

def expectation (μ : FiniteDistribution Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, μ.weight x * f x

def probability (μ : FiniteDistribution Ω) (event : Ω → Bool) : ℝ :=
  ∑ x, if event x then μ.weight x else 0

theorem probability_nonnegative (μ : FiniteDistribution Ω) (event : Ω → Bool) :
    0 ≤ μ.probability event := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact μ.nonnegative x
  · exact le_rfl

theorem probability_le_one (μ : FiniteDistribution Ω) (event : Ω → Bool) :
    μ.probability event ≤ 1 := by
  rw [← μ.normalized]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact μ.nonnegative x

@[simp] theorem probability_true (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => true) = 1 := by
  simpa [probability] using μ.normalized

@[simp] theorem probability_false (μ : FiniteDistribution Ω) :
    μ.probability (fun _ => false) = 0 := by
  simp [probability]

theorem probability_mono (μ : FiniteDistribution Ω) {event event' : Ω → Bool}
    (h : ∀ x, event x = true → event' x = true) :
    μ.probability event ≤ μ.probability event' := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : event x = true
  · simp [hx, h x hx]
  · simp [hx]
    split
    · exact μ.nonnegative x
    · exact le_rfl

def transport (μ : FiniteDistribution Ω) (equiv : Ω ≃ Γ) : FiniteDistribution Γ where
  weight y := μ.weight (equiv.symm y)
  nonnegative y := μ.nonnegative (equiv.symm y)
  normalized := by rw [equiv.symm.sum_comp, μ.normalized]

/-- Independent repeated sampling, including the single empty tuple at n=0. -/
def iid (μ : FiniteDistribution Ω) (n : Nat) : FiniteDistribution (Fin n → Ω) where
  weight x := ∏ i, μ.weight (x i)
  nonnegative x := Finset.prod_nonneg fun i _ => μ.nonnegative (x i)
  normalized := by rw [← Fintype.sum_pow, μ.normalized, one_pow]

end FiniteDistribution

abbrev Strategy (Q₁ Q₂ A₁ A₂ : Type*) := (Q₁ → A₁) × (Q₂ → A₂)

structure Game (Q₁ Q₂ A₁ A₂ : Type*) [Fintype Q₁] [Fintype Q₂]
    [Fintype A₁] [Fintype A₂] where
  questions : FiniteDistribution (Q₁ × Q₂)
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def wins (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂)
    (questions : Q₁ × Q₂) : Bool :=
  G.accepts questions.1 questions.2 (strategy.1 questions.1) (strategy.2 questions.2)

def success (G : Game Q₁ Q₂ A₁ A₂) (strategy : Strategy Q₁ Q₂ A₁ A₂) : ℝ :=
  G.questions.probability (G.wins strategy)

theorem success_le_one (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) : G.success strategy ≤ 1 :=
  G.questions.probability_le_one _

def tupleQuestionEquiv (n : Nat) :
    (Fin n → Q₁ × Q₂) ≃ (Fin n → Q₁) × (Fin n → Q₂) where
  toFun questions := (fun i => (questions i).1, fun i => (questions i).2)
  invFun questions := fun i => (questions.1 i, questions.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Parallel repetition retains arbitrary dependence on each full local tuple. -/
def repetition (G : Game Q₁ Q₂ A₁ A₂) (n : Nat) :
    Game (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { questions := (G.questions.iid n).transport (tupleQuestionEquiv n)
      accepts := fun x y a b => decide (∀ i, G.accepts (x i) (y i) (a i) (b i) = true) }

@[simp] theorem repetition_question_weight (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (questions : (Fin n → Q₁) × (Fin n → Q₂)) :
    (G.repetition n).questions.weight questions =
      ∏ i, G.questions.weight (questions.1 i, questions.2 i) := rfl

@[simp] theorem repetition_accepts_iff (G : Game Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (G.repetition n).accepts x y a b = true ↔
      ∀ i, G.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [repetition]

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.ValueLemmas =====
section
namespace OAI

section

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]

/-- A maximum of the finitely many actual deterministic success probabilities. -/
def value (G : Game Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty G.success

theorem success_le_value (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) : G.success strategy ≤ G.value := by
  classical
  exact Finset.le_sup' G.success (Finset.mem_univ strategy)

theorem value_le_iff (G : Game Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    G.value ≤ bound ↔ ∀ strategy : Strategy Q₁ Q₂ A₁ A₂, G.success strategy ≤ bound := by
  classical
  simp [value, Finset.sup'_le_iff]

theorem exists_optimal_strategy (G : Game Q₁ Q₂ A₁ A₂) :
    ∃ strategy : Strategy Q₁ Q₂ A₁ A₂, G.success strategy = G.value := by
  classical
  obtain ⟨strategy, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Strategy Q₁ Q₂ A₁ A₂))) Finset.univ_nonempty G.success
  exact ⟨strategy, h.symm⟩

theorem value_le_one (G : Game Q₁ Q₂ A₁ A₂) : G.value ≤ 1 :=
  (G.value_le_iff 1).2 G.success_le_one

omit [Nonempty A₁] [Nonempty A₂] in
theorem success_repetition_zero (G : Game Q₁ Q₂ A₁ A₂)
    (strategy : Strategy (Fin 0 → Q₁) (Fin 0 → Q₂) (Fin 0 → A₁) (Fin 0 → A₂)) :
    (G.repetition 0).success strategy = 1 := by
  have h : (G.repetition 0).wins strategy = fun _ => true := by
    funext questions
    simp [wins, repetition]
  unfold success
  rw [h, FiniteDistribution.probability_true]

@[simp] theorem value_repetition_zero (G : Game Q₁ Q₂ A₁ A₂) :
    (G.repetition 0).value = 1 := by
  obtain ⟨strategy, h⟩ := (G.repetition 0).exists_optimal_strategy
  rw [← h]
  exact G.success_repetition_zero strategy

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

section

/-!
Question-dependent stochastic responses are derandomized by sampling complete
answer tables independently before the questions. The table law, marginal law,
and mixture identity are proved from finite products and sums. No derandomization
principle is assumed as a hypothesis or axiom.
-/

namespace UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace FiniteDistribution
variable {Ω Γ Q A : Type*} [Fintype Ω] [Fintype Γ] [Fintype Q] [Fintype A]

theorem eq_of_weight_eq {μ ν : FiniteDistribution Ω}
    (h : ∀ x, μ.weight x = ν.weight x) : μ = ν := by
  cases μ with
  | mk w hw hs =>
    cases ν with
    | mk w' hw' hs' =>
      have he : w = w' := funext h
      cases he
      rfl

/-- Independently sample one response for each possible private question. -/
def table [DecidableEq Q] (responses : Q → FiniteDistribution A) :
    FiniteDistribution (Q → A) := by
  classical
  exact
    { weight := fun answers => ∏ q, (responses q).weight (answers q)
      nonnegative := fun answers => Finset.prod_nonneg fun q _ =>
        (responses q).nonnegative (answers q)
      normalized := by
        rw [← Fintype.prod_sum]
        simp only [FiniteDistribution.normalized, Finset.prod_const_one] }

theorem expectation_table_eval [DecidableEq Q] (responses : Q → FiniteDistribution A)
    (q₀ : Q) (h : A → ℝ) :
    (table responses).expectation (fun answers => h (answers q₀)) =
      (responses q₀).expectation h := by
  classical
  change (∑ answers : Q → A,
    (∏ q, (responses q).weight (answers q)) * h (answers q₀)) =
      ∑ a, (responses q₀).weight a * h a
  calc
    _ = ∑ answers : Q → A,
        ∏ q, (responses q).weight (answers q) *
          (if q = q₀ then h (answers q) else 1) := by
      apply Finset.sum_congr rfl
      intro answers _
      rw [Finset.prod_mul_distrib]
      simp
    _ = ∏ q, ∑ a, (responses q).weight a * (if q = q₀ then h a else 1) :=
      (Fintype.prod_sum (fun q a =>
        (responses q).weight a * (if q = q₀ then h a else 1))).symm
    _ = ∏ q : Q, if q = q₀ then (∑ a, (responses q₀).weight a * h a) else 1 := by
      apply Finset.prod_congr rfl
      intro q _
      by_cases hq : q = q₀
      · subst q
        simp
      · simp [hq, (responses q).normalized]
    _ = _ := by simp

def product (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ) :
    FiniteDistribution (Ω × Γ) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonnegative x := mul_nonneg (μ.nonnegative _) (ν.nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.normalized, mul_one]
    exact μ.normalized

theorem expectation_product (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ)
    (f : Ω × Γ → ℝ) :
    (μ.product ν).expectation f =
      μ.expectation (fun x => ν.expectation (fun y => f (x,y))) := by
  simp only [expectation, product, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem expectation_comm (μ : FiniteDistribution Ω) (ν : FiniteDistribution Γ)
    (f : Ω → Γ → ℝ) :
    μ.expectation (fun x => ν.expectation (f x)) =
      ν.expectation (fun y => μ.expectation (fun x => f x y)) := by
  unfold expectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

theorem expectation_congr (μ : FiniteDistribution Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x = g x) : μ.expectation f = μ.expectation g := by
  unfold expectation
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]
end FiniteDistribution

namespace Game
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]

variable [Nonempty A₁] [Nonempty A₂]

end Game
end
end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.AnalyticCheegerLemmas =====
section
namespace OAI

section

/-!
Finite threshold-overlap estimates used in the Dinur--Steurer argument.
These statements are numerical inequalities, not parallel-repetition premises.
The Boolean gate keeps the constraint predicate inside the overlap energy.
Weights need not be normalized: a finite auxiliary measure is permitted.
-/

namespace UniqueGamesTheorem.Repetition.Analytic

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def quadraticMass (w f g : ι → ℝ) : ℝ :=
  ∑ i, w i * ((f i) ^ 2 + (g i) ^ 2) / 2

def gatedCorrelation (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * f i * g i else 0

def gatedMinimum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * min ((f i) ^ 2) ((g i) ^ 2) else 0

def gatedMaximum (w f g : ι → ℝ) (gate : ι → Bool) : ℝ :=
  ∑ i, if gate i then w i * max ((f i) ^ 2) ((g i) ^ 2) else 0

theorem gatedCorrelation_nonnegative (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ gatedCorrelation w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (mul_nonneg (hw i) (hf i)) (hg i)
  · exact le_rfl

theorem gatedCorrelation_le_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : gatedCorrelation w f g gate ≤ quadraticMass w f g := by
  apply Finset.sum_le_sum
  intro i _
  split
  · have hfg : f i * g i ≤ ((f i) ^ 2 + (g i) ^ 2) / 2 := by
      nlinarith [sq_nonneg (f i - g i)]
    simpa only [← mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left hfg (hw i)
  · exact div_nonneg (mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by norm_num)

theorem gatedMinimum_nonnegative (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ gatedMinimum w f g gate := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

theorem gatedMinimum_add_maximum_le (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedMinimum w f g gate + gatedMaximum w f g gate ≤ 2 * quadraticMass w f g := by
  unfold gatedMinimum gatedMaximum quadraticMass
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : gate i = true
  · simp only [hi, ↓reduceIte]
    have h := min_add_max ((f i) ^ 2) ((g i) ^ 2)
    rw [← mul_add, h]
    ring_nf
    exact le_rfl
  · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_add]
    have := hw i
    positivity

/-- A gated finite Cauchy--Schwarz estimate. This is the algebraic heart of
the threshold-rounding inequality, with no independence assumption. -/
theorem gatedCorrelation_sq_le_min_mul_max (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate * gatedMaximum w f g gate := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    split
    · exact mul_nonneg (hw i) (le_min (sq_nonneg _) (sq_nonneg _))
    · exact le_rfl
  · intro i _
    split
    · exact mul_nonneg (hw i) ((sq_nonneg (f i)).trans (le_max_left _ _))
    · exact le_rfl
  · intro i _
    by_cases hi : gate i = true
    · simp only [hi, ↓reduceIte]
      rcases le_total ((f i) ^ 2) ((g i) ^ 2) with h | h
      · rw [min_eq_left h, max_eq_right h]
        ring_nf
        exact le_rfl
      · rw [min_eq_right h, max_eq_left h]
        ring_nf
        exact le_rfl
    · simp [hi]

theorem gatedCorrelation_sq_le_min_quadratic (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) :
    gatedCorrelation w f g gate ^ 2 ≤
      gatedMinimum w f g gate *
        (2 * quadraticMass w f g - gatedMinimum w f g gate) := by
  have hmax := gatedMinimum_add_maximum_le w f g gate hw
  have hmin := gatedMinimum_nonnegative w f g gate hw
  exact (gatedCorrelation_sq_le_min_mul_max w f g gate hw).trans
    (mul_le_mul_of_nonneg_left (by linarith) hmin)

/-- The near-perfect form suffices for alphabet-independent repetition.
The total squared mass may be at most one, rather than exactly one. -/
theorem gatedMinimum_near_one (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hmass : quadraticMass w f g ≤ 1)
    (hcorrelation : 1 - η ≤ gatedCorrelation w f g gate) :
    1 - Real.sqrt (2 * η) ≤ gatedMinimum w f g gate := by
  have hmin := gatedMinimum_nonnegative w f g gate hw
  have h := gatedCorrelation_sq_le_min_quadratic w f g gate hw
  have hcorr : 0 ≤ gatedCorrelation w f g gate := by linarith
  have hsqcorr : (1 - η) ^ 2 ≤ gatedCorrelation w f g gate ^ 2 := by
    nlinarith
  have hupper : gatedMinimum w f g gate *
      (2 * quadraticMass w f g - gatedMinimum w f g gate) ≤
      gatedMinimum w f g gate * (2 - gatedMinimum w f g gate) := by
    apply mul_le_mul_of_nonneg_left _ hmin
    linarith
  have hsq : (1 - gatedMinimum w f g gate) ^ 2 ≤ 2 * η := by
    nlinarith [sq_nonneg η]
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
  nlinarith [Real.sqrt_nonneg (2 * η)]

/-- Unit-mass form for the joint question-pair and auxiliary-coordinate law. -/
theorem gatedMinimum_unit_mass (w f g : ι → ℝ) (gate : ι → Bool)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hmass : quadraticMass w f g = 1) :
    1 - Real.sqrt (2 * (1 - gatedCorrelation w f g gate)) ≤
      gatedMinimum w f g gate := by
  have hc₀ := gatedCorrelation_nonnegative w f g gate hw hf hg
  have hc₁ := gatedCorrelation_le_mass w f g gate hw
  rw [hmass] at hc₁
  apply gatedMinimum_near_one w f g gate hw
  · linarith
  · linarith
  · exact hmass.le
  · linarith

end
end UniqueGamesTheorem.Repetition.Analytic

end

section

/-!
Scalar parameter selection for the v2 repetition rate.

These results concern powers of real numbers only. In particular, they do not
assert a parallel-repetition theorem for games. The exponent depends only on
the gap and the desired error; no alphabet or logical dimension occurs here.
-/

namespace UniqueGamesTheorem.Repetition

/-- The scalar rate appearing in the alphabet-independent repetition estimate. -/
noncomputable def dsRate (gap : ℝ) : ℝ := 1 - gap ^ 2 / 16

theorem dsRate_nonneg {gap : ℝ} (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1) :
    0 ≤ dsRate gap := by
  dsimp [dsRate]
  nlinarith

end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.AnalyticRateLemmas =====
section
namespace OAI

section

/-!
Elementary scalar estimates used to convert a collision-norm bound into the
alphabet-independent repetition rate. These statements concern real numbers;
they do not assume or assert any repetition theorem for games.
-/

namespace UniqueGamesTheorem.Repetition

end UniqueGamesTheorem.Repetition

end

section

namespace UniqueGamesTheorem.Repetition

theorem sequence_le_power {r : ℝ} (hr : 0 ≤ r) (c : ℕ → ℝ)
    (hzero : c 0 ≤ 1) (hstep : ∀ n, c (n + 1) ≤ r * c n) :
    ∀ n, c n ≤ r ^ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      calc
        c (n + 1) ≤ r * c n := hstep n
        _ ≤ r * r ^ n := mul_le_mul_of_nonneg_left ih hr
        _ = r ^ (n + 1) := by rw [pow_succ, mul_comm]

theorem squared_rate_le_dsRate_sq {gap : ℝ}
    (_hgap₀ : 0 ≤ gap) (_hgap₁ : gap ≤ 1) :
    1 - gap ^ 2 / 8 ≤ dsRate gap ^ 2 := by
  dsimp [dsRate]
  nlinarith only [sq_nonneg (gap ^ 2)]

theorem rate_of_squared_collision_recurrence {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (c v : ℕ → ℝ) (hzero : c 0 ≤ 1)
    (hstep : ∀ n, c (n + 1) ≤ (1 - gap ^ 2 / 8) * c n)
    (hvalue : ∀ n, v n ^ 2 ≤ c n) :
    ∀ n, v n ≤ dsRate gap ^ n := by
  have hr : 0 ≤ 1 - gap ^ 2 / 8 := by nlinarith
  have hpow := sequence_le_power hr c hzero hstep
  intro n
  apply le_of_sq_le_sq _ (pow_nonneg (dsRate_nonneg hgap₀ hgap₁) n)
  calc
    v n ^ 2 ≤ c n := hvalue n
    _ ≤ (1 - gap ^ 2 / 8) ^ n := hpow n
    _ ≤ (dsRate gap ^ 2) ^ n :=
      pow_le_pow_left₀ hr (squared_rate_le_dsRate_sq hgap₀ hgap₁) n
    _ = (dsRate gap ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end UniqueGamesTheorem.Repetition

end

section

/-!
Projection constraints and independent products on the existing classical game
API. A strategy receives only its own full question, even in a product game.
The projection property is an actual uniqueness property of the acceptance
predicate; it is not a premise asserting a repetition bound.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- The left answer determines at most one accepting right answer. Partial
projection predicates are included, as are total projection maps. -/
def IsProjection (G : Game Q₁ Q₂ A₁ A₂) : Prop :=
  ∀ x y a b b', G.accepts x y a b = true →
    G.accepts x y a b' = true → b = b'

/-- Parallel repetition preserves projection constraints, including at n = 0.
There is no restriction that a repeated strategy act coordinatewise. -/
theorem IsProjection.repetition {G : Game Q₁ Q₂ A₁ A₂}
    (hG : IsProjection G) (n : Nat) : IsProjection (G.repetition n) := by
  intro x y a b b' hb hb'
  have h₁ := (G.repetition_accepts_iff n x y a b).mp hb
  have h₂ := (G.repetition_accepts_iff n x y a b').mp hb'
  funext i
  exact hG (x i) (y i) (a i) (b i) (b' i) (h₁ i) (h₂ i)

/-- Regroup independently sampled question pairs into the two local questions. -/
def productQuestionEquiv :
    ((Q₁ × Q₂) × (R₁ × R₂)) ≃ ((Q₁ × R₁) × (Q₂ × R₂)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent conjunction product. Each answer may depend on the full local
pair of questions; locality is inherited from `Game` and `Strategy`. -/
def product (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂) :
    Game (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) where
  questions := (G.questions.product H.questions).transport productQuestionEquiv
  accepts x y a b := G.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2

@[simp] theorem product_question_weight
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (q : (Q₁ × R₁) × (Q₂ × R₂)) :
    (product G H).questions.weight q =
      G.questions.weight (q.1.1, q.2.1) * H.questions.weight (q.1.2, q.2.2) := rfl

@[simp] theorem product_accepts_iff
    (G : Game Q₁ Q₂ A₁ A₂) (H : Game R₁ R₂ B₁ B₂)
    (x : Q₁ × R₁) (y : Q₂ × R₂) (a : A₁ × B₁) (b : A₂ × B₂) :
    (product G H).accepts x y a b = true ↔
      G.accepts x.1 y.1 a.1 b.1 = true ∧ H.accepts x.2 y.2 a.2 b.2 = true := by
  simp [product]

theorem IsProjection.product {G : Game Q₁ Q₂ A₁ A₂} {H : Game R₁ R₂ B₁ B₂}
    (hG : IsProjection G) (hH : IsProjection H) : IsProjection (product G H) := by
  intro x y a b b' hb hb'
  have h₁ := (product_accepts_iff G H x y a b).mp hb
  have h₂ := (product_accepts_iff G H x y a b').mp hb'
  exact Prod.ext (hG _ _ _ _ _ h₁.1 h₂.1) (hH _ _ _ _ _ h₁.2 h₂.2)

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.MixtureLemmas =====
section
namespace OAI

section

/-! Finite shared randomness is an actual convex mixture of distributions. -/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution

open scoped BigOperators
noncomputable section

variable {Seed Ω : Type*} [Fintype Seed] [Fintype Ω]

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

section

/-! Exact finite total variation and its event-probability bound. -/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution

open scoped BigOperators
noncomputable section

variable {Ω : Type*} [Fintype Ω]

def totalVariation (μ ν : FiniteDistribution Ω) : ℝ :=
  (∑ x, |μ.weight x - ν.weight x|) / 2

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.Conditioning =====
section
namespace OAI

section

/-!
Conditioning of actual finite distributions and the selected-coordinate chain
rule used in parallel repetition. A normalized conditional distribution is only
constructed when the conditioning event has strictly positive probability.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

noncomputable section

namespace FiniteDistribution

variable {Ω : Type*} [Fintype Ω]

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  {n : Nat}

end Game

end

end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.SamplingLemmas =====
section
namespace OAI

section

/-!
Exact finite sampling laws used to identify verifier distributions with repeated
game question laws. These are finite sum/product identities, not independence
assumptions about an unspecified distribution.
-/

namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution
open scoped BigOperators
noncomputable section

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

section

/-!
Coordinate reindexing for actual finite distributions and repeated games.
The joint questions are iid across coordinates; coordinate-success events
need not be independent. Strategies permute each player's local questions
and answers, so the resulting strategies remain local.
-/

noncomputable section

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators

namespace FiniteDistribution

end FiniteDistribution

namespace Game

variable {Q₁ Q₂ A₁ A₂ : Type*}
variable [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

end Game
end UniqueGamesTheorem.Foundations.Games

end

end

section

/-!
Finite real probability vectors and information inequalities.

`relativeEntropy` uses the natural logarithm and a real-valued finite sum.
Its theorems require support containment, so a positive numerator is never
silently assigned finite divergence against a zero denominator.
-/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α : Type*} [Fintype α]

noncomputable def totalVariation (p q : α → ℝ) : ℝ :=
  (∑ a, |p a - q a|) / 2

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Finite product-reference entropy decomposition, including zero-probability fibers. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

def product (p : α → ℝ) (q : β → ℝ) : α × β → ℝ := fun ab => p ab.1 * q ab.2

end UniqueGamesTheorem.Foundations.Information

end

section

/-!
Conditional laws on finite spaces, with a normalized default on null rows.
The default remains a probability law when a new input law charges a row
that had zero probability in the original joint distribution.
-/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Exact interfaces between the information vectors and finite game laws. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Statistical distance under finite kernels and event restriction. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α β : Type*} [Fintype α] [Fintype β]

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Finite log-sum estimates, including the side-information entropy budget. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α : Type*} [Fintype α]

end UniqueGamesTheorem.Foundations.Information

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.FactorizationLemmas =====
section
namespace OAI

section

/-!
The finite product algebra of dependency breaking.

Revealing one endpoint of each independently sampled question pair turns the
remaining question weight into a product of two separate functions, one for
each player. Further separate restrictions on the players' answers preserve
this product. The final theorem normalizes the displayed weights, rather than
assuming conditional independence as an abstract hypothesis.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators

noncomputable section

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

variable {X Y : Type*} [Fintype X] [Fintype Y]

def normalizedWeight (weight : X → ℝ) : X → ℝ :=
  fun x => weight x / ∑ x', weight x'

theorem normalizedWeight_isProbability (weight : X → ℝ)
    (hweight : ∀ x, 0 ≤ weight x) (hmass : 0 < ∑ x, weight x) :
    (∀ x, 0 ≤ normalizedWeight weight x) ∧ (∑ x, normalizedWeight weight x) = 1 := by
  constructor
  · intro x
    exact div_nonneg (hweight x) hmass.le
  · simp only [normalizedWeight, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hmass.ne']

end

end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Normalized local completion laws derived from their actual product weights.
Zero rows use explicit default laws and satisfy the same recombination identity.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FiniteDistribution X) : FiniteDistribution X :=
  if h : 0 < ∑ x, w x then
    { weight := normalizedWeight w
      nonnegative := (normalizedWeight_isProbability w hw h).1
      normalized := (normalizedWeight_isProbability w hw h).2 }
  else fallback

theorem sum_mul_normalizeOr (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (fallback : FiniteDistribution X) (x : X) :
    (∑ z, w z) * (normalizeOr w hw fallback).weight x = w x := by
  classical
  have hs : 0 ≤ ∑ z, w z := Finset.sum_nonneg (fun z _ => hw z)
  by_cases h : 0 < ∑ z, w z
  · simp only [normalizeOr, dite_eq_left h, normalizedWeight]
    field_simp
  · have hz : ∑ z, w z = 0 := le_antisymm (le_of_not_gt h) hs
    have hx : w x = 0 := by
      apply le_antisymm _ (hw x)
      have hl := Finset.single_le_sum (fun z _ => hw z) (Finset.mem_univ x)
      simpa only [hz] using hl
    simp [normalizeOr, hz, hx]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-!
Local embedding to single-game strategy transfer for Holenstein's argument.
The embedding law below is explicitly sampled from a finite shared seed and
the base game's actual joint question law. Its distance from the desired
conditioned law is an explicit total-variation expression. Constructing an
embedding with a sufficiently small distance is a separate proof obligation.
-/

namespace UniqueGamesTheorem.Foundations.Games.Game

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ Seed : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂] [Fintype Seed]
  [Nonempty A₁] [Nonempty A₂]

end
end UniqueGamesTheorem.Foundations.Games.Game

end

section

/-! Replacing the input marginal of an actual conditional profile. -/
namespace UniqueGamesTheorem.Foundations.Repetition.ProfileCorrection
open scoped BigOperators
open UniqueGamesTheorem.Foundations.Information
noncomputable section
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

end
end UniqueGamesTheorem.Foundations.Repetition.ProfileCorrection

end

section

/-! The actual single-coordinate dependency-breaking reveal distribution.
The tag records which endpoint of the question pair was revealed. -/

namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

namespace UniqueGamesTheorem.Foundations.Repetition

end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.CollisionLemmas =====
section
namespace OAI

section

/-!
Finite conditional projection kernels for the Dinur--Steurer argument.
The outer distribution samples the right question and the inner distribution
samples the left question conditional on it. These are genuine normalized
finite distributions; no norm inequality or repetition claim is a field.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

structure ProjectionKernel (Q₁ Q₂ A₁ A₂ : Type*)
    [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] where
  outer : FiniteDistribution Q₂
  inner : Q₂ → FiniteDistribution Q₁
  accepts : Q₁ → Q₂ → A₁ → A₂ → Bool
  projection : ∀ x y a b b', accepts x y a b = true →
    accepts x y a b' = true → b = b'

namespace ProjectionKernel
variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

def toGame (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : Game Q₁ Q₂ A₁ A₂ where
  questions :=
    { weight := fun q => K.outer.weight q.2 * (K.inner q.2).weight q.1
      nonnegative := fun q => mul_nonneg (K.outer.nonnegative _) ((K.inner _).nonnegative _)
      normalized := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, FiniteDistribution.normalized, mul_one]
        exact K.outer.normalized }
  accepts := K.accepts

/-- Apply the projection operator to an arbitrary real assignment table. -/
def apply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) : ℝ :=
  ∑ x, (K.inner y).weight x * ∑ a, if K.accepts x y a b then f x a else 0

/-- Squared Hilbert norm, with the actual right-question marginal. -/
def energy (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (f : Q₁ → A₁ → ℝ) : ℝ :=
  ∑ y, K.outer.weight y * ∑ b, K.apply f y b ^ 2

def assignment (labels : Q₁ → A₁) (x : Q₁) (a : A₁) : ℝ := by
  classical
  exact if labels x = a then 1 else 0

def assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) : ℝ := K.energy (assignment labels)

/-- Maximum squared collision norm of an ordinary deterministic left strategy. -/
def collisionValue [Nonempty A₁] (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty K.assignmentEnergy

def vectorEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) : ℝ := ∑ ω, K.energy (f ω)

def vectorMass (f : Ω → Q₁ → A₁ → ℝ) (x : Q₁) : ℝ :=
  ∑ ω, (∑ a, f ω x a) ^ 2

theorem energy_nonneg (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) : 0 ≤ K.energy f := by
  exact Finset.sum_nonneg fun y _ => mul_nonneg (K.outer.nonnegative y)
    (Finset.sum_nonneg fun b _ => sq_nonneg _)

theorem assignmentEnergy_le_collisionValue [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    K.assignmentEnergy labels ≤ K.collisionValue := by
  classical
  exact Finset.le_sup' _ (Finset.mem_univ labels)

theorem collisionValue_le_iff [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (bound : ℝ) :
    K.collisionValue ≤ bound ↔ ∀ labels, K.assignmentEnergy labels ≤ bound := by
  classical
  simp [collisionValue, Finset.sup'_le_iff]

theorem exists_optimal_assignment [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    ∃ labels, K.assignmentEnergy labels = K.collisionValue := by
  classical
  obtain ⟨labels, _, h⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Q₁ → A₁))) Finset.univ_nonempty K.assignmentEnergy
  exact ⟨labels, h.symm⟩

theorem collisionValue_nonneg [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : 0 ≤ K.collisionValue := by
  obtain ⟨labels, h⟩ := K.exists_optimal_assignment
  rw [← h]
  exact K.energy_nonneg _

@[simp] theorem apply_assignment (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) (b : A₂) :
    K.apply (assignment labels) y b =
      ∑ x, if K.accepts x y (labels x) b then (K.inner y).weight x else 0 := by
  classical
  unfold apply assignment
  apply Finset.sum_congr rfl
  intro x _
  have hsum : (∑ a, if K.accepts x y a b then
      (if labels x = a then (1 : ℝ) else 0) else 0) =
      if K.accepts x y (labels x) b then (1 : ℝ) else 0 := by
    have hpoint (a : A₁) :
        (if K.accepts x y a b then (if labels x = a then (1 : ℝ) else 0) else 0) =
        (if a = labels x then (if K.accepts x y a b then (1 : ℝ) else 0) else 0) := by
      by_cases h : a = labels x
      · subst a
        simp
      · simp [h, Ne.symm h]
    simp_rw [hpoint]
    simp
  rw [hsum]
  by_cases h : K.accepts x y (labels x) b = true <;> simp [h]

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Every finite projection game has an exact conditional-kernel representation.
The right question uses its original marginal. Conditional left-question laws
are normalized original rows; zero rows use the original left marginal as a
fallback. Their zero outer weight makes the reconstruction identity valid on
all rows without positivity or support hypotheses.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def leftQuestionMarginal (G : Game Q₁ Q₂ A₁ A₂) : FiniteDistribution Q₁ where
  weight x := ∑ y, G.questions.weight (x, y)
  nonnegative x := Finset.sum_nonneg fun y _ => G.questions.nonnegative (x, y)
  normalized := by
    rw [← Fintype.sum_prod_type]
    exact G.questions.normalized

def rightQuestionMarginal (G : Game Q₁ Q₂ A₁ A₂) : FiniteDistribution Q₂ where
  weight y := ∑ x, G.questions.weight (x, y)
  nonnegative y := Finset.sum_nonneg fun x _ => G.questions.nonnegative (x, y)
  normalized := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact G.questions.normalized

/-- The fallback exists even when the question types were not supplied with
`Nonempty` instances: it is a marginal of the game's actual probability law. -/
def leftGivenRight (G : Game Q₁ Q₂ A₁ A₂) (y : Q₂) : FiniteDistribution Q₁ :=
  UniqueGamesTheorem.Foundations.Repetition.normalizeOr
    (fun x => G.questions.weight (x, y))
    (fun x => G.questions.nonnegative (x, y)) (leftQuestionMarginal G)

/-- Exact disintegration, including right questions of marginal probability
zero. The conditional law is never assumed to reconstruct the question law. -/
theorem rightQuestionMarginal_mul_leftGivenRight
    (G : Game Q₁ Q₂ A₁ A₂) (x : Q₁) (y : Q₂) :
    (rightQuestionMarginal G).weight y * (leftGivenRight G y).weight x =
      G.questions.weight (x, y) :=
  UniqueGamesTheorem.Foundations.Repetition.sum_mul_normalizeOr
    (fun x => G.questions.weight (x, y))
    (fun x => G.questions.nonnegative (x, y)) (leftQuestionMarginal G) x

/-- A projection game's predicate and actual question distribution determine
the conditional kernel used by the collision argument. -/
def kernelOfGame (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    ProjectionKernel Q₁ Q₂ A₁ A₂ where
  outer := rightQuestionMarginal G
  inner := leftGivenRight G
  accepts := G.accepts
  projection := hG

@[simp] theorem kernelOfGame_question_weight
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (q : Q₁ × Q₂) :
    (kernelOfGame G hG).toGame.questions.weight q = G.questions.weight q :=
  rightQuestionMarginal_mul_leftGivenRight G q.1 q.2

@[simp] theorem toGame_kernelOfGame
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    (kernelOfGame G hG).toGame = G := by
  have hq : (kernelOfGame G hG).toGame.questions = G.questions :=
    FiniteDistribution.eq_of_weight_eq (kernelOfGame_question_weight G hG)
  calc
    _ = { questions := G.questions, accepts := G.accepts } := by
      change Game.mk (kernelOfGame G hG).toGame.questions G.accepts =
        Game.mk G.questions G.accepts
      rw [hq]
    _ = G := by cases G; rfl

@[simp] theorem kernelOfGame_success
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G)
    (strategy : Strategy Q₁ Q₂ A₁ A₂) :
    (kernelOfGame G hG).toGame.success strategy = G.success strategy := by
  rw [toGame_kernelOfGame]

@[simp] theorem kernelOfGame_value [Nonempty A₁] [Nonempty A₂]
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) :
    (kernelOfGame G hG).toGame.value = G.value := by
  rw [toGame_kernelOfGame]

end
end UniqueGamesTheorem.Repetition

end

section

/-!
Collision norms are unchanged by bijective encodings of either player's
questions and answers. The distributions, acceptance predicate, and assignment
tables are transported together. This provides the finite-tuple regrouping
needed to pass from one product step to arbitrary parallel repetition.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- Transport both normalized question laws and the projection predicate. -/
def reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) : ProjectionKernel R₁ R₂ B₁ B₂ where
  outer := K.outer.transport eQ₂
  inner y := (K.inner (eQ₂.symm y)).transport eQ₁
  accepts x y a b := K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
  projection := by
    intro x y a b b' hb hb'
    exact eA₂.symm.injective (K.projection _ _ _ _ _ hb hb')

/-- Reindexing the operator equals pulling back its assignment table. -/
theorem apply_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂)
    (f : R₁ → B₁ → ℝ) (y : R₂) (b : B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).apply f y b =
      K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) := by
  classical
  unfold apply
  change (∑ x, (K.inner (eQ₂.symm y)).weight (eQ₁.symm x) *
    ∑ a, if K.accepts (eQ₁.symm x) (eQ₂.symm y) (eA₁.symm a) (eA₂.symm b)
      then f x a else 0) = _
  refine Fintype.sum_equiv eQ₁.symm _ _ ?_
  intro x
  simp only [Equiv.apply_symm_apply]
  congr 1
  refine Fintype.sum_equiv eA₁.symm _ _ ?_
  intro a
  simp only [Equiv.apply_symm_apply]

theorem energy_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (f : R₁ → B₁ → ℝ) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).energy f =
      K.energy (fun x a => f (eQ₁ x) (eA₁ a)) := by
  classical
  unfold energy
  simp_rw [apply_reindex]
  change (∑ y, K.outer.weight (eQ₂.symm y) *
    ∑ b, K.apply (fun x a => f (eQ₁ x) (eA₁ a)) (eQ₂.symm y) (eA₂.symm b) ^ 2) = _
  refine Fintype.sum_equiv eQ₂.symm _ _ ?_
  intro y
  congr 1
  exact Fintype.sum_equiv eA₂.symm _ _ (fun _ => rfl)

theorem assignmentEnergy_reindex (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) (labels : R₁ → B₁) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).assignmentEnergy labels =
      K.assignmentEnergy (fun x => eA₁.symm (labels (eQ₁ x))) := by
  classical
  unfold assignmentEnergy
  rw [energy_reindex]
  congr 1
  funext x a
  unfold assignment
  have h : labels (eQ₁ x) = eA₁ a ↔ eA₁.symm (labels (eQ₁ x)) = a := by
    constructor
    · intro ha
      rw [ha, Equiv.symm_apply_apply]
    · intro ha
      calc
        labels (eQ₁ x) = eA₁ (eA₁.symm (labels (eQ₁ x))) :=
          (eA₁.apply_symm_apply _).symm
        _ = eA₁ a := congrArg eA₁ ha
  rw [h]

/-- No strategy is lost under bijective question and answer encodings. -/
theorem collisionValue_reindex [Nonempty A₁] [Nonempty B₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (eQ₁ : Q₁ ≃ R₁) (eQ₂ : Q₂ ≃ R₂)
    (eA₁ : A₁ ≃ B₁) (eA₂ : A₂ ≃ B₂) :
    (K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue = K.collisionValue := by
  classical
  apply le_antisymm
  · apply ((K.reindex eQ₁ eQ₂ eA₁ eA₂).collisionValue_le_iff _).2
    intro labels
    rw [assignmentEnergy_reindex]
    exact K.assignmentEnergy_le_collisionValue _
  · apply (K.collisionValue_le_iff _).2
    intro labels
    have h := (K.reindex eQ₁ eQ₂ eA₁ eA₂).assignmentEnergy_le_collisionValue
      (fun x => eA₁ (labels (eQ₁.symm x)))
    simpa only [assignmentEnergy_reindex, Equiv.symm_apply_apply] using h

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-! A conjunction product cannot have greater classical value than either
factor. The proof freezes the other factor's question pair as a shared random
seed, obtaining ordinary local strategies and then using finite derandomization.
No assertion of independence of success events is used. -/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace FiniteLaw

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

end FiniteLaw

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

end
end UniqueGamesTheorem.Repetition

end

section

/-! Comparison of the actual classical game value with the squared collision
norm. Both directions are proved for the normalized conditional kernel, including
partial projection constraints and zero-weight questions. -/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

theorem sq_expectation_le_expectation_sq {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) (f : Ω → ℝ) :
    μ.expectation f ^ 2 ≤ μ.expectation (fun x => f x ^ 2) := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset Ω))
    (r := fun x => μ.weight x * f x)
    (f := μ.weight) (g := fun x => μ.weight x * f x ^ 2)
    (fun x _ => μ.nonnegative x)
    (fun x _ => mul_nonneg (μ.nonnegative x) (sq_nonneg _))
    (fun x _ => by ring_nf; exact le_rfl)
  simpa only [μ.normalized, one_mul, FiniteDistribution.expectation] using h

theorem apply_assignment_nonneg (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) (b : A₂) :
    0 ≤ K.apply (assignment labels) y b := by
  rw [apply_assignment]
  exact (K.inner y).probability_nonnegative (fun x => K.accepts x y (labels x) b)

/-- The projected distribution has total mass at most one; missing mass is the
possibility that a partial projection rejects the chosen left answer. -/
theorem sum_apply_assignment_le_one (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (y : Q₂) :
    (∑ b, K.apply (assignment labels) y b) ≤ 1 := by
  classical
  simp only [apply_assignment]
  rw [Finset.sum_comm, ← (K.inner y).normalized]
  apply Finset.sum_le_sum
  intro x _
  by_cases hex : ∃ b, K.accepts x y (labels x) b = true
  · obtain ⟨b₀, hb₀⟩ := hex
    have hiff : ∀ b, K.accepts x y (labels x) b = true ↔ b = b₀ := by
      intro b
      constructor
      · intro hb
        exact K.projection x y (labels x) b b₀ hb hb₀
      · rintro rfl
        exact hb₀
    simp only [hiff]
    simp
  · have hnone : ∀ b, K.accepts x y (labels x) b ≠ true := by
      intro b hb
      exact hex ⟨b, hb⟩
    simpa [hnone] using (K.inner y).nonnegative x

theorem success_eq_outer_apply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (s : Strategy Q₁ Q₂ A₁ A₂) :
    K.toGame.success s =
      K.outer.expectation (fun y => K.apply (assignment s.1) y (s.2 y)) := by
  classical
  simp only [Game.success, Game.wins, toGame, FiniteDistribution.probability,
    FiniteDistribution.expectation, apply_assignment, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : K.accepts x y (s.1 x) (s.2 y) = true <;> simp [h]

theorem success_sq_le_assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (s : Strategy Q₁ Q₂ A₁ A₂) :
    K.toGame.success s ^ 2 ≤ K.assignmentEnergy s.1 := by
  rw [success_eq_outer_apply]
  calc
    _ ≤ K.outer.expectation
        (fun y => K.apply (assignment s.1) y (s.2 y) ^ 2) :=
      sq_expectation_le_expectation_sq K.outer _
    _ ≤ K.assignmentEnergy s.1 := by
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonnegative y)
      exact Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ (s.2 y))

theorem value_sq_le_collisionValue [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    K.toGame.value ^ 2 ≤ K.collisionValue := by
  obtain ⟨s, hs⟩ := K.toGame.exists_optimal_strategy
  rw [← hs]
  exact (K.success_sq_le_assignmentEnergy s).trans (K.assignmentEnergy_le_collisionValue s.1)

/-- Choose the actual best right answer separately at each right question. -/
theorem exists_best_response [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    ∃ answers : Q₂ → A₂, ∀ y b,
      K.apply (assignment labels) y b ≤ K.apply (assignment labels) y (answers y) := by
  classical
  have h : ∀ y, ∃ b : A₂, ∀ b',
      K.apply (assignment labels) y b' ≤ K.apply (assignment labels) y b := by
    intro y
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset A₂)) Finset.univ_nonempty
      (fun b => K.apply (assignment labels) y b)
    refine ⟨b, fun b' => ?_⟩
    rw [← hb]
    exact Finset.le_sup' _ (Finset.mem_univ b')
  exact ⟨fun y => Classical.choose (h y), fun y b => Classical.choose_spec (h y) b⟩

theorem assignmentEnergy_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (labels : Q₁ → A₁) :
    K.assignmentEnergy labels ≤ K.toGame.value := by
  obtain ⟨answers, hanswers⟩ := K.exists_best_response labels
  calc
    _ ≤ K.toGame.success (labels, answers) := by
      rw [success_eq_outer_apply]
      apply Finset.sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (K.outer.nonnegative y)
      calc
        _ ≤ ∑ b, K.apply (assignment labels) y b *
            K.apply (assignment labels) y (answers y) := by
          apply Finset.sum_le_sum
          intro b _
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hanswers y b)
            (K.apply_assignment_nonneg labels y b)
        _ = (∑ b, K.apply (assignment labels) y b) *
            K.apply (assignment labels) y (answers y) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * K.apply (assignment labels) y (answers y) :=
          mul_le_mul_of_nonneg_right (K.sum_apply_assignment_le_one labels y)
            (K.apply_assignment_nonneg labels y (answers y))
        _ = _ := one_mul _
    _ ≤ K.toGame.value := K.toGame.success_le_value _

theorem collisionValue_le_value [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    K.collisionValue ≤ K.toGame.value :=
  (K.collisionValue_le_iff _).mpr K.assignmentEnergy_le_value

theorem collisionValue_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) : K.collisionValue ≤ 1 :=
  K.collisionValue_le_value.trans K.toGame.value_le_one

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Determinization of a nonnegative vector with one label chosen per vertex.
Every vertex retains its total mass. The objective is an arbitrary nonnegative
weighted sum of squares of linear functionals, so coefficients may have either
sign. Sampling complete label tables gives the original vector as its mean;
finite variance and an attained maximum then supply a deterministic table.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open UniqueGamesTheorem.Foundations.Games

noncomputable section

variable {V A T : Type*} [Fintype V] [Fintype A] [Fintype T]

/-- The mass at each vertex, before or after determinization. -/
def rowMass (h : V → A → ℝ) (v : V) : ℝ := ∑ a, h v a

/-- Move the full mass of each row to its selected label. -/
def deterministicVector [DecidableEq A] (h : V → A → ℝ) (labels : V → A)
    (v : V) (a : A) : ℝ :=
  if a = labels v then rowMass h v else 0

omit [Fintype V] in
@[simp] theorem deterministicVector_rowMass [DecidableEq A]
    (h : V → A → ℝ) (labels : V → A) (v : V) :
    rowMass (deterministicVector h labels) v = rowMass h v := by
  simp [rowMass, deterministicVector]

omit [Fintype V] in
theorem rowMass_nonnegative (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a) (v : V) :
    0 ≤ rowMass h v :=
  Finset.sum_nonneg (fun a _ => hh v a)

omit [Fintype V] in
theorem deterministicVector_nonnegative [DecidableEq A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (labels : V → A) (v : V) (a : A) :
    0 ≤ deterministicVector h labels v a := by
  unfold deterministicVector
  split
  · exact rowMass_nonnegative h hh v
  · exact le_rfl

@[simp] theorem deterministicVector_linear_image [DecidableEq A]
    (h : V → A → ℝ) (labels : V → A) (c : V → A → ℝ) :
    (∑ v, ∑ a, c v a * deterministicVector h labels v a) =
      ∑ v, c v (labels v) * rowMass h v := by
  simp [deterministicVector, mul_ite]

omit [Fintype V] in
theorem entry_eq_zero_of_rowMass_eq_zero (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (hz : rowMass h v = 0) (a : A) :
    h v a = 0 := by
  have hle : h v a ≤ rowMass h v :=
    Finset.single_le_sum (fun b _ => hh v b) (Finset.mem_univ a)
  exact le_antisymm (hz ▸ hle) (hh v a)

/-- A zero row is harmless and uses a fixed fallback label. -/
def rowLaw [Nonempty A] (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (v : V) : FiniteDistribution A := by
  classical
  exact if hz : rowMass h v = 0 then
    { weight := fun a => if a = Classical.choice (inferInstance : Nonempty A) then 1 else 0
      nonnegative := fun a => by split <;> norm_num
      normalized := by simp }
  else
    { weight := fun a => h v a / rowMass h v
      nonnegative := fun a => div_nonneg (hh v a) (rowMass_nonnegative h hh v)
      normalized := by
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ hz }

omit [Fintype V] in
theorem rowLaw_expectation_mul_mass [Nonempty A] (h : V → A → ℝ)
    (hh : ∀ v a, 0 ≤ h v a) (v : V) (f : A → ℝ) :
    (rowLaw h hh v).expectation (fun a => f a * rowMass h v) =
      ∑ a, f a * h v a := by
  classical
  by_cases hz : rowMass h v = 0
  · have he : ∀ a, h v a = 0 := entry_eq_zero_of_rowMass_eq_zero h hh v hz
    simp [FiniteDistribution.expectation, hz, he]
  · simp only [rowLaw, hz, ↓reduceDIte, FiniteDistribution.expectation]
    apply Finset.sum_congr rfl
    intro a _
    field_simp [hz]

/-- Finite Jensen for the square, proved by expanding nonnegative variance. -/
theorem square_expectation_le {Ω : Type*} [Fintype Ω]
    (law : FiniteDistribution Ω) (f : Ω → ℝ) :
    law.expectation f ^ 2 ≤ law.expectation (fun x => f x ^ 2) := by
  let m := law.expectation f
  have h : 0 ≤ law.expectation (fun x => (f x - m) ^ 2) := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (law.nonnegative x) (sq_nonneg _)
  have he : law.expectation (fun x => (f x - m) ^ 2) =
      law.expectation (fun x => f x ^ 2) - m ^ 2 := by
    unfold FiniteDistribution.expectation
    calc
      _ = ∑ x, ((law.weight x * f x ^ 2 - 2 * m * (law.weight x * f x)) +
          law.weight x * m ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, law.normalized]
        change (law.expectation (fun x => f x ^ 2) - 2 * m * m) + 1 * m ^ 2 = _
        simp only [FiniteDistribution.expectation]
        ring
  rw [he] at h
  dsimp [m] at h
  linarith

theorem exists_expectation_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (law : FiniteDistribution Ω) (f : Ω → ℝ) :
    ∃ x, law.expectation f ≤ f x := by
  classical
  let M := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset Ω)) Finset.univ_nonempty f
  refine ⟨x, ?_⟩
  calc
    law.expectation f ≤ ∑ y, law.weight y * M := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' f (Finset.mem_univ y)) (law.nonnegative y)
    _ = M := by rw [← Finset.sum_mul, law.normalized, one_mul]
    _ = f x := hx

/-- One label per vertex preserves every row's mass and can only improve the
nonnegative weighted squared image under any fixed linear map. In particular,
the same theorem applies separately at each coordinate of a vector-valued
assignment; no product or independence property of those coordinates is used. -/
theorem exists_deterministic_preserving_mass [Nonempty A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ labels : V → A,
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, c t v (labels v) * rowMass h v) ^ 2 := by
  classical
  let law := FiniteDistribution.table (rowLaw h hh)
  let X (t : T) (labels : V → A) : ℝ :=
    ∑ v, c t v (labels v) * rowMass h v
  have hmean (t : T) : law.expectation (X t) = ∑ v, ∑ a, c t v a * h v a := by
    change (∑ labels : V → A, law.weight labels *
      ∑ v, c t v (labels v) * rowMass h v) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    change (FiniteDistribution.table (rowLaw h hh)).expectation
      (fun labels => c t v (labels v) * rowMass h v) = _
    exact (FiniteDistribution.expectation_table_eval (rowLaw h hh) v
      (fun a => c t v a * rowMass h v)).trans
        (rowLaw_expectation_mul_mass h hh v (c t v))
  have hjensen (t : T) : (∑ v, ∑ a, c t v a * h v a) ^ 2 ≤
      law.expectation (fun labels => X t labels ^ 2) := by
    rw [← hmean]
    exact square_expectation_le law (X t)
  have hsum : (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
      ∑ t, w t * law.expectation (fun labels => X t labels ^ 2) := by
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_left (hjensen t) (hw t)
  have heq : (∑ t, w t * law.expectation (fun labels => X t labels ^ 2)) =
      law.expectation (fun labels => ∑ t, w t * X t labels ^ 2) := by
    unfold FiniteDistribution.expectation
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro labels _
    apply Finset.sum_congr rfl
    intro t _
    ring
  obtain ⟨labels, hlabels⟩ := exists_expectation_le law
    (fun labels => ∑ t, w t * X t labels ^ 2)
  rw [heq] at hsum
  exact ⟨labels, hsum.trans hlabels⟩

/-- The same conclusion stated directly as a deterministic nonnegative vector.
Its row masses are exactly those of the original vector. -/
theorem exists_deterministic_vector [Nonempty A] [DecidableEq A]
    (h : V → A → ℝ) (hh : ∀ v a, 0 ≤ h v a)
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (c : T → V → A → ℝ) :
    ∃ labels : V → A,
      (∀ v a, 0 ≤ deterministicVector h labels v a) ∧
      (∀ v, rowMass (deterministicVector h labels) v = rowMass h v) ∧
      (∑ t, w t * (∑ v, ∑ a, c t v a * h v a) ^ 2) ≤
        ∑ t, w t * (∑ v, ∑ a, c t v a * deterministicVector h labels v a) ^ 2 := by
  obtain ⟨labels, hlabels⟩ := exists_deterministic_preserving_mass h hh w hw c
  refine ⟨labels, deterministicVector_nonnegative h hh labels,
    deterministicVector_rowMass h labels, ?_⟩
  simpa only [deterministicVector_linear_image] using hlabels

end

end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.RoundingPaddingLemmas =====
section
namespace OAI

section

/-! Finite vertex-specific padding of nonnegative vectors to unit squared row
mass. The new coordinates can only increase any nonnegative relation energy. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]

def rowSquareMass (f : V → Ω → ℝ) (v : V) : ℝ := ∑ ω, (f v ω) ^ 2

def paddedAmplitude [DecidableEq V] (f : V → Ω → ℝ) (v : V) : Ω ⊕ V → ℝ
  | Sum.inl ω => f v ω
  | Sum.inr w => if v = w then Real.sqrt (1 - rowSquareMass f v) else 0

def paddedLabel (a : V → Ω → A) (fallback : A) (v : V) : Ω ⊕ V → A
  | Sum.inl ω => a v ω
  | Sum.inr _ => fallback

omit [Fintype V] in
theorem paddedAmplitude_nonnegative [DecidableEq V] (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (v : V) (ω : Ω ⊕ V) :
    0 ≤ paddedAmplitude f v ω := by
  cases ω with
  | inl ω => exact hf v ω
  | inr w =>
      simp only [paddedAmplitude]
      split
      · exact Real.sqrt_nonneg _
      · exact le_rfl

theorem paddedAmplitude_row [DecidableEq V] (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v ≤ 1) (v : V) :
    rowSquareMass (paddedAmplitude f) v = 1 := by
  have hs : Real.sqrt (1 - rowSquareMass f v) ^ 2 = 1 - rowSquareMass f v :=
    Real.sq_sqrt (sub_nonneg.mpr (hrow v))
  simp only [rowSquareMass] at hs
  simp only [rowSquareMass, Fintype.sum_sum_type, paddedAmplitude]
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ v), hs]
  ring

def pairEnergy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.expectation fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then f (left e) ω * f (right e) ω else 0

def pairOverlap (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) : ℝ :=
  ν.expectation fun e => ∑ ω,
    if R e (a (left e) ω) (a (right e) ω)
      then min ((f (left e) ω) ^ 2) ((f (right e) ω) ^ 2) else 0

theorem pairEnergy_le_padded [DecidableEq V] (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (fallback : A) :
    pairEnergy ν left right R a f ≤
      pairEnergy ν left right R (paddedLabel a fallback) (paddedAmplitude f) := by
  unfold pairEnergy FiniteDistribution.expectation
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (ν.nonnegative e)
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [paddedLabel, paddedAmplitude]
  have hnonneg : 0 ≤ ∑ w : V,
      if R e fallback fallback then
        (if left e = w then Real.sqrt (1 - rowSquareMass f (left e)) else 0) *
          (if right e = w then Real.sqrt (1 - rowSquareMass f (right e)) else 0)
      else 0 := by
    apply Finset.sum_nonneg
    intro w _
    split
    · exact mul_nonneg (paddedAmplitude_nonnegative f hf (left e) (Sum.inr w))
        (paddedAmplitude_nonnegative f hf (right e) (Sum.inr w))
    · exact le_rfl
  exact le_add_of_nonneg_right hnonneg

end
end UniqueGamesTheorem.Repetition

end

section

/-! Flatten the genuine finite occurrence law together with the auxiliary
coordinate into the Cheeger inequality. The occurrence may retain hidden
information; both endpoint label tables still depend only on their vertex. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V A Ω E : Type*} [Fintype V] [Fintype Ω] [Fintype E]

omit [Fintype V] in
theorem pairQuadraticMass_eq_one (ν : FiniteDistribution E) (left right : E → V)
    (f : V → Ω → ℝ) (hrow : ∀ v, rowSquareMass f v = 1) :
    Analytic.quadraticMass (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2) = 1 := by
  unfold Analytic.quadraticMass
  rw [Fintype.sum_prod_type]
  have he (e : E) :
      (∑ ω, ν.weight e * ((f (left e) ω) ^ 2 + (f (right e) ω) ^ 2) / 2) =
        ν.weight e := by
    calc
      _ = ν.weight e *
          ((∑ ω, (f (left e) ω) ^ 2) + (∑ ω, (f (right e) ω) ^ 2)) / 2 := by
        simp only [div_eq_mul_inv, mul_add, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, Finset.sum_mul]
      _ = ν.weight e := by
        change ν.weight e * (rowSquareMass f (left e) + rowSquareMass f (right e)) / 2 = _
        rw [hrow, hrow]
        ring
  simp_rw [he]
  exact ν.normalized

omit [Fintype V] in
theorem pairGatedCorrelation_eq_energy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedCorrelation (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairEnergy ν left right R a f := by
  simp only [Analytic.gatedCorrelation, pairEnergy, FiniteDistribution.expectation,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]

omit [Fintype V] in
theorem pairGatedMinimum_eq_overlap (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ) :
    Analytic.gatedMinimum (fun p : E × Ω => ν.weight p.1)
      (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
      (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2)) =
      pairOverlap ν left right R a f := by
  simp only [Analytic.gatedMinimum, pairOverlap, FiniteDistribution.expectation,
    Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero]

omit [Fintype V] in
theorem pairEnergy_le_one_of_unit_rows (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) : pairEnergy ν left right R a f ≤ 1 := by
  have h := Analytic.gatedCorrelation_le_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonnegative p.1)
  rw [pairGatedCorrelation_eq_energy, pairQuadraticMass_eq_one ν left right f hrow] at h
  exact h

omit [Fintype V] in
/-- The overlap used by finite threshold sampling is large whenever the
actual weighted occurrence energy is large. -/
theorem pairOverlap_ge_energy (ν : FiniteDistribution E) (left right : E → V)
    (R : E → A → A → Bool) (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    1 - Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
      pairOverlap ν left right R a f := by
  have h := Analytic.gatedMinimum_unit_mass (fun p : E × Ω => ν.weight p.1)
    (fun p => f (left p.1) p.2) (fun p => f (right p.1) p.2)
    (fun p => R p.1 (a (left p.1) p.2) (a (right p.1) p.2))
    (fun p => ν.nonnegative p.1) (fun p => hf (left p.1) p.2)
    (fun p => hf (right p.1) p.2) (pairQuadraticMass_eq_one ν left right f hrow)
  rw [pairGatedCorrelation_eq_energy, pairGatedMinimum_eq_overlap] at h
  exact h

end
end UniqueGamesTheorem.Repetition

end

section

/-!
The collision norm as an actual finite distribution on symmetrized edges.
An edge retains the hidden common right question, while each label remains a
function of its own left question.  Projection uniqueness turns the sum over
common right answers into a Boolean compatibility predicate exactly.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open Foundations.Games
open scoped BigOperators

noncomputable section

noncomputable local instance ugDecInst1 (a : Prop) : Decidable a := Classical.propDecidable a

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

abbrev SymmetricEdge (Q₁ Q₂ : Type*) := Q₂ × Q₁ × Q₁

def symmetricLeft (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.1

def symmetricRight (e : SymmetricEdge Q₁ Q₂) : Q₁ := e.2.2

def symmetricDistribution (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    FiniteDistribution (SymmetricEdge Q₁ Q₂) where
  weight e := K.outer.weight e.1 * (K.inner e.1).weight e.2.1 *
    (K.inner e.1).weight e.2.2
  nonnegative e := mul_nonneg
    (mul_nonneg (K.outer.nonnegative _) ((K.inner _).nonnegative _))
    ((K.inner _).nonnegative _)
  normalized := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ y, K.outer.weight y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ x, K.outer.weight y * (K.inner y).weight x := by
            apply Finset.sum_congr rfl
            intro x _
            dsimp only
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
          _ = K.outer.weight y := by
            rw [← Finset.mul_sum, (K.inner y).normalized, mul_one]
      _ = 1 := K.outer.normalized

def symmetricAccept (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (e : SymmetricEdge Q₁ Q₂) (a a' : A₁) : Bool := by
  classical
  exact decide (∃ b, K.accepts e.2.1 e.1 a b = true ∧
    K.accepts e.2.2 e.1 a' b = true)

/-- A coordinate has one possible nonzero label at each question. -/
def singleLabelVector (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ)
    (ω : Ω) (x : Q₁) (b : A₁) : ℝ := by
  classical
  exact if a x ω = b then f x ω else 0

theorem sum_projection_gates (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (y : Q₂) (x x' : Q₁) (a a' : A₁) (r s : ℝ) :
    (∑ b, (if K.accepts x y a b then r else 0) *
      (if K.accepts x' y a' b then s else 0)) =
        if K.symmetricAccept (y, x, x') a a' then r * s else 0 := by
  classical
  by_cases hex : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true
  · obtain ⟨b₀, hb₀, hb₀'⟩ := hex
    have hex' : ∃ b, K.accepts x y a b = true ∧ K.accepts x' y a' b = true :=
      ⟨b₀, hb₀, hb₀'⟩
    simp only [symmetricAccept, hex', decide_true, ite_true]
    calc
      _ = (if K.accepts x y a b₀ then r else 0) *
          (if K.accepts x' y a' b₀ then s else 0) := by
        apply Finset.sum_eq_single b₀
        · intro b _ hne
          have hb : K.accepts x y a b ≠ true := by
            intro hb
            exact hne (K.projection x y a b b₀ hb hb₀)
          simp [hb]
        · simp
      _ = r * s := by simp [hb₀, hb₀']
  · simp only [symmetricAccept, hex, decide_false, Bool.false_eq_true, ite_false]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : K.accepts x y a b = true
    · have hb' : K.accepts x' y a' b ≠ true := fun hb' => hex ⟨b, hb, hb'⟩
      simp [hb']
    · simp [hb]

theorem apply_single_label (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (f : Q₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => if labels x = a then f x else 0) y b =
      ∑ x, (K.inner y).weight x * (if K.accepts x y (labels x) b then f x else 0) := by
  classical
  unfold apply
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  calc
    _ = ∑ a, if labels x = a then
        (if K.accepts x y (labels x) b then f x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : labels x = a
      · subst a
        simp
      · simp [ha]
    _ = _ := by simp

theorem energy_single_label (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) (f : Q₁ → ℝ) :
    K.energy (fun x a => if labels x = a then f x else 0) =
      K.symmetricDistribution.expectation (fun e =>
        if K.symmetricAccept e (labels (symmetricLeft e)) (labels (symmetricRight e))
          then f (symmetricLeft e) * f (symmetricRight e) else 0) := by
  classical
  have hexpand (y : Q₂) :
      (∑ b, (∑ x, (K.inner y).weight x *
        (if K.accepts x y (labels x) b then f x else 0)) ^ 2) =
      ∑ x, ∑ x', (K.inner y).weight x * (K.inner y).weight x' *
        (if K.symmetricAccept (y, x, x') (labels x) (labels x')
          then f x * f x' else 0) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    calc
      _ = (K.inner y).weight x * (K.inner y).weight x' *
          ∑ b, (if K.accepts x y (labels x) b then f x else 0) *
            (if K.accepts x' y (labels x') b then f x' else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [K.sum_projection_gates]
  unfold energy
  simp_rw [K.apply_single_label, hexpand]
  simp only [FiniteDistribution.expectation, symmetricDistribution,
    Fintype.sum_prod_type, symmetricLeft, symmetricRight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro x' _
  simp only [mul_assoc]
  rfl

/-- Coordinate expansion and the symmetrized edge law agree exactly. -/
theorem vectorEnergy_singleLabelVector (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (a : Q₁ → Ω → A₁) (f : Q₁ → Ω → ℝ) :
    K.vectorEnergy (singleLabelVector a f) =
      pairEnergy K.symmetricDistribution symmetricLeft symmetricRight K.symmetricAccept a f := by
  classical
  unfold vectorEnergy singleLabelVector
  simp_rw [K.energy_single_label]
  unfold pairEnergy FiniteDistribution.expectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum]

/-- Ordinary deterministic labelings give the collision assignment energy. -/
theorem symmetric_probability_eq_assignmentEnergy (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (labels : Q₁ → A₁) :
    K.symmetricDistribution.probability (fun e =>
      K.symmetricAccept e (labels (symmetricLeft e)) (labels (symmetricRight e))) =
        K.assignmentEnergy labels := by
  classical
  change _ = K.energy (fun x a => if labels x = a then (1 : ℝ) else 0)
  rw [K.energy_single_label]
  simp only [FiniteDistribution.probability, FiniteDistribution.expectation,
    mul_ite, mul_one, mul_zero]

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
Apply finite positive-vector determinization to the actual projection kernel.
The target coordinates retain both the right question and the right answer.
The selected label may depend on the auxiliary coordinate, but only on its own
left question. Every question's squared vector mass is preserved exactly.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open scoped BigOperators

noncomputable section

noncomputable local instance ugDecInst2 (a : Prop) : Decidable a := Classical.propDecidable a

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

/-- Explicit matrix coefficients of the projection operator. -/
def linearCoefficient (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (t : Q₂ × A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner t.1).weight x * (if K.accepts x t.1 a t.2 then 1 else 0)

theorem apply_eq_linearCoefficient_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply h y b = ∑ x, ∑ a, K.linearCoefficient (y, b) x a * h x a := by
  unfold apply
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : K.accepts x y a b = true <;> simp [linearCoefficient, ha]

theorem energy_eq_linearCoefficient_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) :
    K.energy h = ∑ t : Q₂ × A₂, K.outer.weight t.1 *
      (∑ x, ∑ a, K.linearCoefficient t x a * h x a) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← K.apply_eq_linearCoefficient_sum, ← Finset.mul_sum]
  rfl

/-- Scalar kernel determinization preserves the whole mass at every question. -/
theorem exists_energy_le_deterministicVector [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Q₁ → A₁ → ℝ) (hh : ∀ x a, 0 ≤ h x a) :
    ∃ labels : Q₁ → A₁,
      K.energy h ≤ K.energy (deterministicVector h labels) := by
  classical
  obtain ⟨labels, _, _, hlabels⟩ := exists_deterministic_vector h hh
    (fun t : Q₂ × A₂ => K.outer.weight t.1)
    (fun t => K.outer.nonnegative t.1) K.linearCoefficient
  refine ⟨labels, ?_⟩
  rw [K.energy_eq_linearCoefficient_sum, K.energy_eq_linearCoefficient_sum]
  exact hlabels

/-- The amplitude at a question is the sum of its original label entries. -/
def vectorAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) (ω : Ω) : ℝ :=
  rowMass (h ω) x

omit [Fintype Q₁] [Fintype Ω] in
theorem vectorAmplitude_nonnegative (h : Ω → Q₁ → A₁ → ℝ)
    (hh : ∀ ω x a, 0 ≤ h ω x a) (x : Q₁) (ω : Ω) :
    0 ≤ vectorAmplitude h x ω :=
  rowMass_nonnegative (h ω) (hh ω) x

omit [Fintype Q₁] in
@[simp] theorem rowSquareMass_vectorAmplitude (h : Ω → Q₁ → A₁ → ℝ) (x : Q₁) :
    rowSquareMass (vectorAmplitude h) x = vectorMass h x := rfl

/-- Auxiliary coordinates are determinized separately; they need not be
independent, normalized, or nonempty. -/
theorem exists_vectorEnergy_le_singleLabelVector [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (h : Ω → Q₁ → A₁ → ℝ) (hh : ∀ ω x a, 0 ≤ h ω x a) :
    ∃ labels : Q₁ → Ω → A₁,
      K.vectorEnergy h ≤ K.vectorEnergy (singleLabelVector labels (vectorAmplitude h)) := by
  classical
  have hex (ω : Ω) := K.exists_energy_le_deterministicVector (h ω) (hh ω)
  let labels (ω : Ω) : Q₁ → A₁ := Classical.choose (hex ω)
  have hlabels (ω : Ω) : K.energy (h ω) ≤
      K.energy (deterministicVector (h ω) (labels ω)) := Classical.choose_spec (hex ω)
  refine ⟨fun x ω => labels ω x, ?_⟩
  apply Finset.sum_le_sum
  intro ω _
  have heq : deterministicVector (h ω) (labels ω) =
      singleLabelVector (fun x ω => labels ω x) (vectorAmplitude h) ω := by
    funext x a
    by_cases ha : a = labels ω x
    · simp [deterministicVector, singleLabelVector, vectorAmplitude, ha]
    · simp [deterministicVector, singleLabelVector, ha, Ne.symm ha]
  exact heq ▸ hlabels ω

end

end UniqueGamesTheorem.Repetition.ProjectionKernel

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.Rectangle =====
section
namespace OAI

section

/-! An actual finite probability rectangle implementing all thresholds from a
fixed finite list. The seed distribution is shared; each local acceptance test
depends only on its own density. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {α : Type*} [Fintype α]

private theorem sum_div_const {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, f i) / c = ∑ i, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

abbrev RectangleSeed (thresholds : List ℝ) (α : Type*) :=
  α × Fin (thresholdPartition thresholds).length

def rectangleWeight (thresholds : List ℝ) (seed : RectangleSeed thresholds α) : ℝ :=
  ((thresholdPartition thresholds)[seed.2].hi - (thresholdPartition thresholds)[seed.2].lo) /
    (Fintype.card α : ℝ)

def rectangleAccept (thresholds : List ℝ) (density : α → ℝ)
    (seed : RectangleSeed thresholds α) : Bool :=
  decide ((thresholdPartition thresholds)[seed.2].lo < density seed.1)

theorem rectangleWeight_nonnegative (thresholds : List ℝ) (seed : RectangleSeed thresholds α) :
    0 ≤ rectangleWeight thresholds seed :=
  div_nonneg (sub_nonneg.mpr ((thresholdPartition thresholds)[seed.2].valid)) (by positivity)

theorem rectangleWeight_normalized [Nonempty α] (thresholds : List ℝ) :
    ∑ seed : RectangleSeed thresholds α, rectangleWeight thresholds seed = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow (a : α) : (∑ i, rectangleWeight thresholds (a, i)) =
      1 / (Fintype.card α : ℝ) := by
    unfold rectangleWeight
    rw [← sum_div_const, sum_interval_get (fun I => I.hi - I.lo), partition_total_mass]
  simp_rw [hrow]
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [hc]

def rectangleDistribution [Nonempty α] (thresholds : List ℝ) :
    Games.FiniteDistribution (RectangleSeed thresholds α) where
  weight := rectangleWeight thresholds
  nonnegative := rectangleWeight_nonnegative thresholds
  normalized := rectangleWeight_normalized thresholds

theorem rectangle_row_mass (thresholds : List ℝ) (density : α → ℝ) (a : α)
    (hm : density a ∈ thresholds) (h0 : 0 ≤ density a) (h1 : density a ≤ 1) :
    (∑ i, if rectangleAccept thresholds density (a, i) then
      rectangleWeight thresholds (a, i) else 0) = density a / (Fintype.card α : ℝ) := by
  calc
    _ = (∑ i : Fin (thresholdPartition thresholds).length,
        if (thresholdPartition thresholds)[i].lo < density a then
          (thresholdPartition thresholds)[i].hi - (thresholdPartition thresholds)[i].lo else 0) /
        (Fintype.card α : ℝ) := by
      rw [sum_div_const]
      apply Finset.sum_congr rfl
      intro i _
      simp [rectangleAccept, rectangleWeight, ite_div]
    _ = density a / (Fintype.card α : ℝ) := by
      rw [sum_interval_get (fun I => if I.lo < density a then I.hi - I.lo else 0),
        partition_acceptance_mass thresholds (density a) hm h0 h1]

theorem rectangle_acceptance_mass (thresholds : List ℝ) (density : α → ℝ)
    (hm : ∀ a, density a ∈ thresholds) (h0 : ∀ a, 0 ≤ density a)
    (h1 : ∀ a, density a ≤ 1) :
    eventMass (rectangleWeight thresholds) (rectangleAccept thresholds density) =
      (∑ a, density a) / (Fintype.card α : ℝ) := by
  unfold eventMass
  rw [Fintype.sum_prod_type]
  simp_rw [rectangle_row_mass thresholds density _ (hm _) (h0 _) (h1 _)]
  rw [sum_div_const]

omit [Fintype α] in theorem rectangle_and (thresholds : List ℝ) (p q : α → ℝ) :
    (fun seed => rectangleAccept thresholds p seed && rectangleAccept thresholds q seed) =
      rectangleAccept thresholds (fun a => min (p a) (q a)) := by
  funext seed
  simp [rectangleAccept]

theorem min_mem_thresholds (thresholds : List ℝ) {x y : ℝ} (hx : x ∈ thresholds)
    (hy : y ∈ thresholds) : min x y ∈ thresholds := by
  by_cases h : x ≤ y <;> simp [min_def, h, hx, hy]

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.LabelBound =====
section
namespace OAI

section

/-! Per-label diagonal lower bounds for the actual finite shared sampler.
These bounds retain the output label, which is necessary for comparing the
sampler's output distribution with a prescribed diagonal distribution. -/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

noncomputable section

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]

def localSample (accept : σ → Bool) (decode : σ → α) (fallback : α)
    (proposals : List σ) : α :=
  ((firstAccepted accept proposals).map decode).getD fallback

section Rectangle

variable [Fintype α] [Nonempty α]

end Rectangle

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.SharedProfiles =====
section
namespace OAI

section

/-!
A single finite rectangle proposal law for two finite families of distributions.
The subdivision includes every density appearing in either family.  Consequently
the local samplers share a seed space independently of their particular inputs.
-/

namespace UniqueGamesTheorem.Foundations.CorrelatedSampling

open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ S : Type*} [Fintype Q₁] [Fintype Q₂] [Fintype S]

end

end UniqueGamesTheorem.Foundations.CorrelatedSampling

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.Variation =====
section
namespace OAI

section

/-!
Finite total-variation operations used by the dependency-breaking argument.
All statements concern the displayed real weight functions. In particular,
conditioning rescales actual restricted weights, and kernels act by finite sums.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Information

variable {α β : Type*} [Fintype α] [Fintype β]

end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.Overlap =====
section
namespace OAI

section

/-!
Direct diagonal-overlap comparison for the finite correlated sampler.
All quantities are finite weight arrays; no reference sampler or embedding
claim is assumed. The final theorem consumes the per-label lower bound that
is proved for the actual finite threshold sampler in CorrelatedSampling.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Information

end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.KernelSampling =====
section
namespace OAI

section

/-!
Exact sampling of two conditional kernels from one finite weighted shared seed.
The seed consists of independent full response tables and is independent of the
questions. Supported-coordinate repairs preserve the sampled laws and enforce
the designated coordinate even on seeds of weight zero. The seed is not claimed
to be uniform: the kernel weights may be arbitrary real numbers.
-/

namespace UniqueGamesTheorem.Foundations.Games

open scoped BigOperators
noncomputable section

namespace FiniteDistribution

end FiniteDistribution

namespace KernelSampling

section Completion

variable {I A B S : Type*} [DecidableEq I]

end Completion

end KernelSampling
end
end UniqueGamesTheorem.Foundations.Games

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.FinishBoundsLemmas =====
section
namespace OAI

section

/-!
Scalar estimates for the construction. These lemmas
only perform the stated rounding/subdivision/repetition arithmetic; they do
not assume or assert an unproved repetition theorem or hardness result.
-/

namespace UniqueGamesTheorem.Explicit.FinishBounds

end UniqueGamesTheorem.Explicit.FinishBounds

end

section

/-!
Finite occurrence presentations used by the rounding/subdivision construction.
An occurrence has its own identifier: its endpoints need not be distinct and
different occurrences may have the same endpoints. The bipartite target records
injectivity of the pair of endpoints, which is precisely the required simplicity.
No hardness or analytic premise enters these structures.
-/

namespace UniqueGamesTheorem.Explicit

structure OccurrenceGame (V E A : Type*) where
  source : E → V
  target : E → V
  permutation : E → Equiv.Perm A

structure BipartiteGame (L R E A : Type*) where
  left : E → L
  right : E → R
  permutation : E → Equiv.Perm A
  simple : Function.Injective (fun e => (left e, right e))

namespace OccurrenceGame

end OccurrenceGame

namespace BipartiteGame

end BipartiteGame

end UniqueGamesTheorem.Explicit

end

section

/-!
The four-edge subdivision.
Every input occurrence has its own three interior vertices, even when
the original endpoints coincide or another occurrence has the same endpoints.
The left/right presentation inverts the permutation on the fourth edge.
-/

namespace UniqueGamesTheorem.Explicit

open scoped BigOperators

namespace OccurrenceGame

variable {V E A : Type*} [Fintype E] [DecidableEq A]

def satisfiedCount (g : OccurrenceGame V E A) (a : V → A) : Nat :=
  ∑ e, if g.permutation e (a (g.source e)) = a (g.target e) then 1 else 0

variable [Fintype V] [Fintype A]

noncomputable def maxSatisfied (g : OccurrenceGame V E A) : Nat := by
  classical
  exact Finset.univ.sup (satisfiedCount g)

noncomputable def value (g : OccurrenceGame V E A) : ℝ :=
  (maxSatisfied g : ℝ) / Fintype.card E

end OccurrenceGame

namespace BipartiteGame

variable {L R E A : Type*} [Fintype E] [DecidableEq A]

def satisfiedCount (g : BipartiteGame L R E A) (a : L → A) (b : R → A) : Nat :=
  ∑ e, if g.permutation e (a (g.left e)) = b (g.right e) then 1 else 0

variable [Fintype L] [Fintype R] [Fintype A]

noncomputable def maxSatisfied (g : BipartiteGame L R E A) : Nat := by
  classical
  exact Finset.univ.sup (fun ab : (L → A) × (R → A) => satisfiedCount g ab.1 ab.2)

noncomputable def value (g : BipartiteGame L R E A) : ℝ :=
  (maxSatisfied g : ℝ) / Fintype.card E

end BipartiteGame

namespace Subdivision

variable {V E A : Type*}

/-- Original vertices and the middle vertices `q_e`. -/
abbrev Left (V E : Type*) := V ⊕ E

/-- `false` is `p_e`, and `true` is `r_e`. -/
abbrev Right (E : Type*) := E × Bool

abbrev Edge (E : Type*) := E × Fin 4

def left (g : OccurrenceGame V E A) (ei : Edge E) : Left V E :=
  if ei.2 = 0 then Sum.inl (g.source ei.1)
  else if ei.2 = 3 then Sum.inl (g.target ei.1)
  else Sum.inr ei.1

def right (ei : Edge E) : Right E := (ei.1, decide (2 ≤ ei.2.val))

def permutation (g : OccurrenceGame V E A) (ei : Edge E) : Equiv.Perm A :=
  if ei.2 = 3 then (g.permutation ei.1).symm else Equiv.refl A

/-- The private occurrence identifier prevents parallel edges after subdivision.
This also handles a loop, which becomes a genuine four-cycle. -/
theorem endpoints_injective (g : OccurrenceGame V E A) :
    Function.Injective (fun ei : Edge E => (left g ei, right ei)) := by
  rintro ⟨e, i⟩ ⟨f, j⟩ h
  have hef : e = f := congrArg (fun x => x.2.1) h
  subst f
  fin_cases i <;> fin_cases j <;> simp_all [left, right]

def game (g : OccurrenceGame V E A) :
    BipartiteGame (Left V E) (Right E) (Edge E) A where
  left := left g
  right := right
  permutation := permutation g
  simple := endpoints_injective g

variable [DecidableEq A]

variable [Fintype E]

@[simp] theorem edge_count : Fintype.card (Edge E) = 4 * Fintype.card E := by
  simp [Edge, Nat.mul_comm]

@[simp] theorem left_count [Fintype V] :
    Fintype.card (Left V E) = Fintype.card V + Fintype.card E := by
  simp [Left]

@[simp] theorem right_count : Fintype.card (Right E) = 2 * Fintype.card E := by
  simp [Right, Nat.mul_comm]

variable [Fintype V] [Fintype A] [Nonempty A]

end Subdivision

end UniqueGamesTheorem.Explicit

end

section

/-! Exact composition identities for finite distribution maps. -/
namespace UniqueGamesTheorem.Foundations.Games.FiniteDistribution
open scoped BigOperators
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

end
end UniqueGamesTheorem.Foundations.Games.FiniteDistribution

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.MaskedVariation =====
section
namespace OAI

section

/-! Exact variation decomposition for the two choices of revealed endpoint.
The support of the actual reveal profiles makes both branch identities valid,
including zero-probability revealed endpoints. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
noncomputable section
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Model =====
section
namespace OAI

namespace UniqueGamesTheorem.Foundations.Target

end UniqueGamesTheorem.Foundations.Target

namespace UniqueGamesTheorem.BinaryFormula

open UniqueGamesTheorem.Foundations

end UniqueGamesTheorem.BinaryFormula

namespace UniqueGamesTheorem.BinaryEncoding

open BinaryFormula

end UniqueGamesTheorem.BinaryEncoding

namespace UniqueGamesTheorem.BinaryLanguage

open UniqueGamesTheorem.Foundations

end UniqueGamesTheorem.BinaryLanguage

namespace UniqueGamesTheorem.Integration.BinaryLinear

end UniqueGamesTheorem.Integration.BinaryLinear

namespace UniqueGamesTheorem.Integration.TranslationTarget

open UniqueGamesTheorem.Foundations
open Target

end UniqueGamesTheorem.Integration.TranslationTarget

namespace UniqueGamesTheorem.Foundations.Complexity

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity

open Target

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

open Turing

end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

namespace UniqueGamesTheorem.Explicit.MachineOutputContract

open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators

end UniqueGamesTheorem.Explicit.MachineOutputContract

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Foundations.PinskerLemmas =====
section
namespace OAI

section

/-!
A finite Pinsker inequality with a nonoptimal constant, sufficient for the
information bound used by Holenstein: TV(p,q)^2 ≤ D_nat(p || q).
The proof factors the L1 distance through square roots and uses log t ≤ t-1.
-/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {α : Type*} [Fintype α]

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Tensorization and conditioning for finite independent coordinates. -/

namespace UniqueGamesTheorem.Foundations.Information

open scoped BigOperators

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]

end UniqueGamesTheorem.Foundations.Information

end

section

/-! Finite side-information conditioning bound from tensorization and log-sum.
All zero likelihood rows have an explicit normalized fallback. -/
namespace UniqueGamesTheorem.Foundations.Information
open scoped BigOperators

variable {J I A : Type*}
variable [Fintype J] [Fintype I] [Fintype A] [DecidableEq I]

variable {T V : Type*} [Fintype T] [Fintype V] [Nonempty V]

end UniqueGamesTheorem.Foundations.Information

end

section

namespace UniqueGamesTheorem.Foundations.Target

end UniqueGamesTheorem.Foundations.Target

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.SelectedInformationLemmas =====
section
namespace OAI

section

/-! Concrete selected-coordinate questions and answer labels for the
side-information inequality. The event is the actual repeated game's selected
success event. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]
  {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Conditioning bounds for the actual repeated-game question marginals.
The likelihood and its normalizer are derived from the selected-win event.
The final estimate retains only the unselected coordinates. -/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games Information

noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂]
  {n : Nat}

end

end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The actual full selected-answer and reveal law conditioned on success.
Its factorization is derived from the explicit independent question law. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-!
Identification of the auxiliary selected-answer/reveal law with the actual
repeated-game question law conditioned on selected-coordinate success.
The proof sums out answer labels and reveal variables before merging the
selected and unselected question coordinates.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games Information
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The selected-success likelihood factors into a fixed verifier check and
two separate tests on the local deterministic answers. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open Games
noncomputable section
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.PartialRevealLemmas =====
section
namespace OAI

section

/-! Removing one independent reveal from the explicit product law. The
likelihood can be any function of the questions and outside data. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
noncomputable section
variable {I T X Y : Type*} [Fintype I] [DecidableEq I] [Fintype T]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The actual sum-tagged reveal law separates into local endpoint factors.
The fair reveal probability is retained in those factors. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games
noncomputable section
variable {I X Y : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The side-information estimate for the explicit coordinate marginals of
the selected-answer/reveal law, followed by removal of one reveal variable. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section
variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Conversion of the actual selected-label information bound into the
alphabet budget, followed by finite averaging over unused coordinates. -/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : ℕ}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The common data used by the two local simulators is the actual
selected-answer law with only the embedded coordinate's reveal removed. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Conditional common-data profiles, with their error measured against the
actual endpoint-reveal reference and the actual question marginal. -/
namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games Information
noncomputable section
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

end
end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Games.SelectedCommonMarginalLemmas =====
section
namespace OAI

section

/-! The common-data law has exactly the actual selected-event question marginal.
Removing the fair endpoint reveal and regrouping the outside data preserve
the embedded question pair. -/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games Information
noncomputable section

variable {I T X Y : Type*} [Fintype I] [DecidableEq I] [Fintype T]
  [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-!
Actual local completions of the unused questions, conditioned on common data
and the player's own embedded question. The raw row factors are explicit
finite weights. Their normalization reconstructs the actual selected common
law, including zero rows. The fallback independently samples base marginal
questions and then inserts the local input at the embedded coordinate.
-/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games
noncomputable section

section LocalNormalization

variable {I X Y : Type*} [Fintype I] [DecidableEq I]
  [Fintype X] [Fintype Y]

end LocalNormalization

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! The actual local completion mixture reproduces the repeated question law
conditioned on the selected wins. All hidden coordinates and reveal variables
are explicitly summed out. -/

namespace UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators
open Games
noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [DecidableEq Q₁] [DecidableEq Q₂] {n : Nat}

end
end UniqueGamesTheorem.Foundations.Repetition

end

section

/-! Actual finite shared seed laws for the bounded correlated sampler. -/

namespace UniqueGamesTheorem.Foundations.Repetition

open scoped BigOperators
open Games
noncomputable section

universe u

def TraceSeed (σ : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => σ × TraceSeed σ n

instance traceSeedFintype {σ : Type*} [Fintype σ] (n : Nat) : Fintype (TraceSeed σ n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (σ × TraceSeed σ n))

instance traceSeedUniqueZero {σ : Type*} : Unique (TraceSeed σ 0) :=
  inferInstanceAs (Unique PUnit)

def traceList {σ : Type*} : (n : Nat) → TraceSeed σ n → List σ
  | 0, _ => []
  | n + 1, seed => seed.1 :: traceList n seed.2

def traceSeedLaw {σ : Type*} [Fintype σ] (μ : FiniteDistribution σ) :
    (n : Nat) → FiniteDistribution (TraceSeed σ n)
  | 0 => { weight := fun _ => 1, nonnegative := by intro; norm_num,
           normalized := by simp }
  | n + 1 => μ.product (traceSeedLaw μ n)

theorem traceSeedLaw_expectation {σ : Type*} [Fintype σ]
    (μ : FiniteDistribution σ) (n : Nat) (f : List σ → ℝ) :
    (traceSeedLaw μ n).expectation (fun seed => f (traceList n seed)) =
      CorrelatedSampling.traceAverage μ.weight n f := by
  induction n generalizing f with
  | zero => simp [traceSeedLaw, traceList, FiniteDistribution.expectation,
      CorrelatedSampling.traceAverage]
  | succ n ih =>
      change (μ.product (traceSeedLaw μ n)).expectation
        (fun seed => f (seed.1 :: traceList n seed.2)) = _
      rw [FiniteDistribution.expectation_product]
      simp only [CorrelatedSampling.traceAverage, FiniteDistribution.expectation]
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      exact ih (fun xs => f (s :: xs))

section Rectangle

open CorrelatedSampling

variable {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
  [Nonempty S] [DecidableEq S]

end Rectangle

end
end UniqueGamesTheorem.Foundations.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.RoundingSampling =====
section
namespace OAI

section

/-!
Correlated rounding of finite partial assignments of equal density. A common
finite list of seeds is scanned locally at every vertex. An edge succeeds when
the first seed accepted by either endpoint is a jointly accepted good seed.
The finite truncation error is at most `(1 - density)^n`. Maximizing over the finite
set of deterministic labelings removes that error. No infinite random seed or
assumed rounding principle is used.
-/

namespace UniqueGamesTheorem.Repetition

open UniqueGamesTheorem.Foundations.Games
open UniqueGamesTheorem.Foundations.CorrelatedSampling
open UniqueGamesTheorem.Foundations.Repetition
open scoped BigOperators

noncomputable section

variable {V S A : Type*} [Fintype V] [Fintype S] [Fintype A]

def partialPairMass (μ : FiniteDistribution S) (accept : V → S → Bool)
    (label : V → S → A) (R : V → V → A → A → Bool) (x y : V) : ℝ :=
  μ.probability (fun s => accept x s && accept y s && R x y (label x s) (label y s))

def partialEdgeMass {E : Type*} (μ : FiniteDistribution S) (accept : V → S → Bool)
    (label : V → S → A) (left right : E → V) (R : E → A → A → Bool) (e : E) : ℝ :=
  μ.probability (fun s => accept (left e) s && accept (right e) s &&
    R e (label (left e) s) (label (right e) s))

def partialLabelScore {E : Type*} [Fintype E] (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool) (f : V → A) : ℝ :=
  ν.probability (fun e => R e (f (left e)) (f (right e)))

def partialSample (accept : V → S → Bool) (label : V → S → A)
    (fallback : A) (proposals : List S) (v : V) : A :=
  localSample (accept v) (label v) fallback proposals

private theorem expectation_mono' {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    μ.expectation f ≤ μ.expectation g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (h x) (μ.nonnegative x)

private theorem expectation_const' {Ω : Type*} [Fintype Ω]
    (μ : FiniteDistribution Ω) (c : ℝ) : μ.expectation (fun _ => c) = c := by
  simp [FiniteDistribution.expectation, ← Finset.sum_mul, μ.normalized]

omit [Fintype V] [Fintype S] [Fintype A] in
private theorem first_good_relation_le (accept : V → S → Bool)
    (label : V → S → A) (R : V → V → A → A → Bool)
    (fallback : A) (x y : V) (proposals : List S) :
    goodFirstIndicator (fun s => accept x s || accept y s)
      (fun s => accept x s && accept y s && R x y (label x s) (label y s)) proposals ≤
    (if R x y (partialSample accept label fallback proposals x)
      (partialSample accept label fallback proposals y) then 1 else 0) := by
  classical
  cases hfirst : firstAccepted (fun s => accept x s || accept y s) proposals with
  | none =>
      simp only [goodFirstIndicator, hfirst]
      split <;> norm_num
  | some s =>
      by_cases hg : (accept x s && accept y s && R x y (label x s) (label y s)) = true
      · have hp : (accept x s = true ∧ accept y s = true) ∧
            R x y (label x s) (label y s) = true := by simpa using hg
        have hs := first_union_common (accept x) (accept y) proposals s hfirst hp.1.1 hp.1.2
        simp [goodFirstIndicator, hfirst, partialSample, localSample,
          hs.1, hs.2, hp.1.1, hp.1.2, hp.2]
      · simp only [goodFirstIndicator, hfirst, hg, Bool.false_eq_true, ite_false]
        split <;> norm_num

omit [Fintype V] [Fintype A] in
private theorem partial_mass_bounds (μ : FiniteDistribution S)
    (accept : V → S → Bool) (label : V → S → A)
    (R : V → V → A → A → Bool) (density : ℝ)
    (hdensity : ∀ v, μ.probability (accept v) = density) (x y : V) :
    0 ≤ partialPairMass μ accept label R x y ∧
    partialPairMass μ accept label R x y ≤ density ∧
    density ≤ μ.probability (fun s => accept x s || accept y s) ∧
    μ.probability (fun s => accept x s || accept y s) +
      partialPairMass μ accept label R x y ≤ 2 * density := by
  refine ⟨μ.probability_nonnegative _, ?_, ?_, ?_⟩
  · rw [← hdensity x]
    apply μ.probability_mono
    intro s hs
    have hp : (accept x s = true ∧ accept y s = true) ∧
        R x y (label x s) (label y s) = true := by simpa using hs
    exact hp.1.1
  · rw [← hdensity x]
    exact μ.probability_mono (fun s hs => by simp [hs])
  · calc
      _ ≤ μ.probability (accept x) + μ.probability (accept y) := by
        unfold partialPairMass FiniteDistribution.probability
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        cases hx : accept x s <;> cases hy : accept y s <;>
          cases hr : R x y (label x s) (label y s) <;>
          simp [hx, hy, hr]
        linarith [μ.nonnegative s]
      _ = 2 * density := by rw [hdensity x, hdensity y]; ring

private theorem partial_ratio_bound {g u density : ℝ} (hdensity : 0 < density)
    (hg : 0 ≤ g) (hlu : density ≤ u) (hug : u + g ≤ 2 * density) :
    2 * (g / density) - 1 ≤ g / u := by
  have hu : 0 < u := lt_of_lt_of_le hdensity hlu
  apply (le_div_iff₀ hu).2
  by_cases hsgn : 2 * (g / density) - 1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hsgn hu.le).trans hg
  · have hcoeff : 0 ≤ 2 * g - density := by
      have hd : 1 < 2 * g / density := by
        rw [mul_div_assoc]
        linarith
      have := (lt_div_iff₀ hdensity).mp hd
      linarith
    have hm := mul_le_mul_of_nonneg_left hug hcoeff
    have heq : (2 * (g / density) - 1) * u = ((2 * g - density) * u) / density := by
      field_simp [ne_of_gt hdensity]
    rw [heq]
    apply (div_le_iff₀ hdensity).2
    nlinarith [sq_nonneg (density - g)]

omit [Fintype V] [Fintype A] in
/-- Pointwise success bound for the actual shared finite first-accept sampler.
The relation may depend on the ordered pair and need not be symmetric. -/
theorem partialSample_pair_lower (μ : FiniteDistribution S)
    (accept : V → S → Bool) (label : V → S → A)
    (R : V → V → A → A → Bool) (fallback : A) (density : ℝ)
    (hdensity₀ : 0 < density) (hdensity : ∀ v, μ.probability (accept v) = density)
    (x y : V) (n : Nat) :
    2 * (partialPairMass μ accept label R x y / density) - 1 - (1 - density) ^ n ≤
      traceAverage μ.weight n (fun proposals =>
        if R x y (partialSample accept label fallback proposals x)
          (partialSample accept label fallback proposals y) then 1 else 0) := by
  classical
  let union : S → Bool := fun s => accept x s || accept y s
  let good : S → Bool := fun s =>
    accept x s && accept y s && R x y (label x s) (label y s)
  obtain ⟨hg, _, hlu, hug⟩ := partial_mass_bounds μ accept label R density hdensity x y
  have hu : 0 < eventMass μ.weight union := lt_of_lt_of_le hdensity₀ hlu
  have hm : eventMass μ.weight (fun s => union s && good s) =
      partialPairMass μ accept label R x y := by
    unfold eventMass partialPairMass FiniteDistribution.probability
    apply Finset.sum_congr rfl
    intro s _
    cases hx : accept x s <;> cases hy : accept y s <;> simp [union, good, hx, hy]
  have hfirst := goodFirstMass_lower_bound μ.weight union good
    μ.nonnegative μ.normalized hu n
  rw [hm] at hfirst
  have hactual := traceAverage_mono μ.weight μ.nonnegative n _ _
    (first_good_relation_le accept label R fallback x y)
  rw [goodFirstIndicator_law μ.weight _ _ μ.normalized n] at hactual
  have hcompl := eventMass_complement μ.weight union μ.normalized
  have hre : eventMass μ.weight (fun s => !(union s)) ≤ 1 - density := by
    change density ≤ eventMass μ.weight union at hlu
    linarith
  have hp := pow_le_pow_left₀
    (eventMass_nonneg μ.weight (fun s => !(union s)) μ.nonnegative) hre n
  have hr := partial_ratio_bound hdensity₀ hg hlu hug
  change 2 * (partialPairMass μ accept label R x y / density) - 1 ≤
    partialPairMass μ accept label R x y / eventMass μ.weight union at hr
  change goodFirstMass μ.weight union good n ≤ _ at hactual
  linarith

private theorem expectation_partial_lower {E : Type*} [Fintype E]
    (ν : FiniteDistribution E) (g : E → ℝ) (density tail : ℝ) :
    ν.expectation (fun xy => 2 * (g xy / density) - 1 - tail) =
      2 * (ν.expectation g / density) - 1 - tail := by
  unfold FiniteDistribution.expectation
  calc
    _ = ∑ xy, (2 / density * (ν.weight xy * g xy) - (1 + tail) * ν.weight xy) := by
      apply Finset.sum_congr rfl
      intro xy _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ν.normalized]
      ring

/-- Finite partial-assignment correlated rounding. Every vertex has acceptance
probability `density`. The normalized accepted good-pair mass `T` gives an actual
deterministic labeling with success at least `2*T - 1`. -/
theorem exists_labeling_ge_partial {E : Type*} [Fintype E] [Nonempty V] [Nonempty A]
    (μ : FiniteDistribution S) (ν : FiniteDistribution E)
    (accept : V → S → Bool) (label : V → S → A)
    (left right : E → V) (R : E → A → A → Bool) (density : ℝ) (hdensity₀ : 0 < density)
    (hdensity : ∀ v, μ.probability (accept v) = density) :
    ∃ f : V → A,
      2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1 ≤
        partialLabelScore ν left right R f := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨best, _, hbest⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (V → A))) Finset.univ_nonempty (partialLabelScore ν left right R)
  have hmax (f : V → A) :
      partialLabelScore ν left right R f ≤ partialLabelScore ν left right R best := by
    rw [← hbest]
    exact Finset.le_sup' (partialLabelScore ν left right R) (Finset.mem_univ f)
  have hbounded (n : Nat) :
      2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1 -
        (1 - density) ^ n ≤ partialLabelScore ν left right R best := by
    let seeds := traceSeedLaw μ n
    let sample := fun seed => partialSample accept label fallback (traceList n seed)
    have hpoint (e : E) := partialSample_pair_lower μ accept label (fun _ _ => R e)
      fallback density hdensity₀ hdensity (left e) (right e) n
    change ∀ e : E, 2 * (partialEdgeMass μ accept label left right R e / density) - 1 -
      (1 - density) ^ n ≤ traceAverage μ.weight n (fun proposals =>
        if R e (partialSample accept label fallback proposals (left e))
          (partialSample accept label fallback proposals (right e)) then 1 else 0) at hpoint
    have hlower := expectation_mono' ν hpoint
    rw [expectation_partial_lower] at hlower
    have hswitch :
        ν.expectation (fun e => traceAverage μ.weight n (fun proposals =>
          if R e (partialSample accept label fallback proposals (left e))
            (partialSample accept label fallback proposals (right e)) then 1 else 0)) =
        seeds.expectation (fun seed => partialLabelScore ν left right R (sample seed)) := by
      simp_rw [← traceSeedLaw_expectation μ n]
      rw [FiniteDistribution.expectation_comm]
      apply FiniteDistribution.expectation_congr
      intro seed
      simp [partialLabelScore, FiniteDistribution.probability,
        FiniteDistribution.expectation, sample, mul_ite]
    rw [hswitch] at hlower
    have hupper := expectation_mono' seeds (fun seed => hmax (sample seed))
    rw [expectation_const'] at hupper
    exact hlower.trans hupper
  refine ⟨best, ?_⟩
  have hdensity₁ : density ≤ 1 := by
    rw [← hdensity (Classical.choice (inferInstance : Nonempty V))]
    exact μ.probability_le_one _
  by_contra hn
  have hgap : 0 <
      (2 * (ν.expectation (partialEdgeMass μ accept label left right R) / density) - 1) -
        partialLabelScore ν left right R best := sub_pos.mpr (lt_of_not_ge hn)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - density)
    (by linarith : 1 - density < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hgap)).exists
  linarith [hbounded n]

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.RoundingThresholdLemmas =====
section
namespace OAI

section

/-!
Exact finite threshold expansion for unit vectors.  A shared seed chooses one
coordinate and one atom of the common threshold partition.  Squared amplitudes
are acceptance probabilities, and joint acceptance has the coordinatewise
minimum law.  The construction permits arbitrary vertex-dependent labels and
arbitrary relations between their labels.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations Games CorrelatedSampling

noncomputable section

variable {V Ω A : Type*} [Fintype V] [Fintype Ω]

/-- All squared amplitudes, including repetitions, determine a single shared
finite threshold partition. -/
def thresholdLevels (f : V → Ω → ℝ) : List ℝ := by
  classical
  exact (Finset.univ : Finset (V × Ω)).toList.map (fun p => f p.1 p.2 ^ 2)

theorem square_mem_thresholdLevels (f : V → Ω → ℝ) (x : V) (ω : Ω) :
    f x ω ^ 2 ∈ thresholdLevels f := by
  classical
  apply List.mem_map.mpr
  exact ⟨(x, ω), by simp, rfl⟩

/-- The seed is a coordinate and a finite threshold interval. -/
abbrev ThresholdSeed (f : V → Ω → ℝ) := RectangleSeed (thresholdLevels f) Ω

def thresholdDistribution [Nonempty Ω] (f : V → Ω → ℝ) :
    FiniteDistribution (ThresholdSeed f) := rectangleDistribution (thresholdLevels f)

def thresholdAccept (f : V → Ω → ℝ) (x : V) : ThresholdSeed f → Bool :=
  rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2)

/-- Labels use only the local vertex and the shared coordinate. -/
def thresholdLabel (f : V → Ω → ℝ) (a : V → Ω → A) (x : V)
    (seed : ThresholdSeed f) : A := a x seed.1

def thresholdRate (Ω : Type*) [Fintype Ω] : ℝ := 1 / Fintype.card Ω

theorem thresholdRate_positive [Nonempty Ω] : 0 < thresholdRate Ω := by
  unfold thresholdRate
  exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos (α := Ω))

omit [Fintype V] in
theorem square_le_one_of_row_norm (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) (ω : Ω) : f x ω ^ 2 ≤ 1 := by
  calc
    _ ≤ ∑ t, f x t ^ 2 :=
      Finset.single_le_sum (fun t _ => sq_nonneg (f x t)) (Finset.mem_univ ω)
    _ = 1 := hnorm x

/-- Every vertex accepts with the same positive mass, independently of its
unit vector.  Nonnegativity of the amplitudes is unnecessary for this lemma. -/
theorem threshold_acceptance_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (x : V) :
    (thresholdDistribution f).probability (thresholdAccept f x) = thresholdRate Ω := by
  change eventMass (rectangleWeight (thresholdLevels f))
    (rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2)) = _
  rw [rectangle_acceptance_mass (thresholdLevels f) _
    (square_mem_thresholdLevels f x) (fun ω => sq_nonneg (f x ω))
    (square_le_one_of_row_norm f hnorm x), hnorm x]
  rfl

/-- Joint acceptance with any relation on the two local labels has exactly the
minimum-overlap mass.  Both vertices use the same coordinate and threshold. -/
theorem threshold_good_pair_mass [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Prop) [DecidableRel R] :
    (thresholdDistribution f).probability (fun seed =>
      (thresholdAccept f x seed && thresholdAccept f y seed) &&
        decide (R (thresholdLabel f a x seed) (thresholdLabel f a y seed))) =
      thresholdRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  classical
  change (∑ seed : RectangleSeed (thresholdLevels f) Ω,
    if (rectangleAccept (thresholdLevels f) (fun ω => f x ω ^ 2) seed &&
        rectangleAccept (thresholdLevels f) (fun ω => f y ω ^ 2) seed) &&
        decide (R (a x seed.1) (a y seed.1)) then
      rectangleWeight (thresholdLevels f) seed else 0) = _
  have hand := congrFun (rectangle_and (thresholdLevels f)
    (fun ω => f x ω ^ 2) (fun ω => f y ω ^ 2))
  simp_rw [hand]
  rw [Fintype.sum_prod_type]
  have hrow (ω : Ω) :
      (∑ i : Fin (thresholdPartition (thresholdLevels f)).length,
        if rectangleAccept (thresholdLevels f)
            (fun t => min (f x t ^ 2) (f y t ^ 2)) (ω, i) &&
            decide (R (a x ω) (a y ω)) then
          rectangleWeight (thresholdLevels f) (ω, i) else 0) =
        (if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0) /
          (Fintype.card Ω : ℝ) := by
    by_cases hR : R (a x ω) (a y ω)
    · simpa only [hR, decide_true, Bool.and_true, ite_true] using
        rectangle_row_mass (thresholdLevels f)
          (fun t => min (f x t ^ 2) (f y t ^ 2)) ω
          (min_mem_thresholds _ (square_mem_thresholdLevels f x ω)
            (square_mem_thresholdLevels f y ω))
          (le_min (sq_nonneg _) (sq_nonneg _))
          ((min_le_left _ _).trans (square_le_one_of_row_norm f hnorm x ω))
    · simp [hR]
  simp_rw [hrow]
  simp only [thresholdRate, div_eq_mul_inv, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  exact mul_comm _ _

/-- Boolean-predicate form used by finite games and the shared sampler. -/
theorem threshold_good_pair_mass_bool [Nonempty Ω] (f : V → Ω → ℝ)
    (hnorm : ∀ x, ∑ ω, f x ω ^ 2 = 1) (a : V → Ω → A)
    (x y : V) (R : A → A → Bool) :
    (thresholdDistribution f).probability (fun seed =>
      (thresholdAccept f x seed && thresholdAccept f y seed) &&
        R (thresholdLabel f a x seed) (thresholdLabel f a y seed)) =
      thresholdRate Ω * ∑ ω,
        if R (a x ω) (a y ω) then min (f x ω ^ 2) (f y ω ^ 2) else 0 := by
  simpa only [Bool.decide_eq_true] using
    threshold_good_pair_mass f hnorm a x y (fun b c => R b c = true)

end

end UniqueGamesTheorem.Repetition

end

section

/-! High-value rounding of finite nonnegative vectors. The finite threshold
partition and bounded shared rejection sampler produce an ordinary deterministic
labeling. The auxiliary edge sample may retain hidden constraint information;
the labeling receives only its local vertex. -/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {V E A Ω : Type*} [Fintype V] [Fintype E] [Fintype A] [Fintype Ω]
  [Nonempty V] [Nonempty A] [Nonempty Ω]

omit [Fintype A] [Nonempty V] [Nonempty A] in
theorem threshold_average_good_mass (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hrow : ∀ v, rowSquareMass f v = 1) :
    ν.expectation (partialEdgeMass (thresholdDistribution f)
      (thresholdAccept f) (thresholdLabel f a) left right R) =
      thresholdRate Ω * pairOverlap ν left right R a f := by
  unfold partialEdgeMass pairOverlap FiniteDistribution.expectation
  simp_rw [threshold_good_pair_mass_bool f hrow a]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- Unit squared row mass converts a large collision energy into a genuinely
local deterministic labeling. All randomness used by the proof is independent
of the sampled constraint, and the final answer has no random seed. -/
theorem exists_labeling_high_value (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v = 1) :
    ∃ labels : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
        partialLabelScore ν left right R labels := by
  obtain ⟨labels, hlabels⟩ := exists_labeling_ge_partial
    (thresholdDistribution f) ν (thresholdAccept f) (thresholdLabel f a)
    left right R (thresholdRate Ω) thresholdRate_positive
    (threshold_acceptance_mass f hrow)
  rw [threshold_average_good_mass ν left right R a f hrow,
    mul_div_cancel_left₀ _ (ne_of_gt (thresholdRate_positive (Ω := Ω)))] at hlabels
  have hoverlap := pairOverlap_ge_energy ν left right R a f hf hrow
  refine ⟨labels, ?_⟩
  linarith

omit [Nonempty Ω] in
/-- Rows of mass at most one are completed by private vertex coordinates.
Their nonnegative contribution only improves the collision energy. -/
theorem exists_labeling_high_value_of_rows_le_one (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1) :
    ∃ labels : V → A,
      1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
        partialLabelScore ν left right R labels := by
  classical
  let fallback : A := Classical.choice inferInstance
  obtain ⟨labels, hlabels⟩ := exists_labeling_high_value ν left right R
    (paddedLabel a fallback) (paddedAmplitude f)
    (paddedAmplitude_nonnegative f hf) (paddedAmplitude_row f hrow)
  have henergy := pairEnergy_le_padded ν left right R a f hf fallback
  have hsqrt := Real.sqrt_le_sqrt (show
      2 * (1 - pairEnergy ν left right R (paddedLabel a fallback) (paddedAmplitude f)) ≤
        2 * (1 - pairEnergy ν left right R a f) by linarith)
  exact ⟨labels, (by linarith :
    1 - 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) ≤
      1 - 2 * Real.sqrt
        (2 * (1 - pairEnergy ν left right R (paddedLabel a fallback)
          (paddedAmplitude f)))).trans hlabels⟩

omit [Nonempty Ω] in
/-- A genuine gap for every deterministic labeling bounds the vector energy
by an alphabet-independent quadratic gap. -/
theorem pairEnergy_le_of_labeling_gap (ν : FiniteDistribution E)
    (left right : E → V) (R : E → A → A → Bool)
    (a : V → Ω → A) (f : V → Ω → ℝ)
    (hf : ∀ v ω, 0 ≤ f v ω) (hrow : ∀ v, rowSquareMass f v ≤ 1)
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ labels : V → A, partialLabelScore ν left right R labels ≤ 1 - g) :
    pairEnergy ν left right R a f ≤ 1 - g ^ 2 / 8 := by
  obtain ⟨labels, hlabels⟩ := exists_labeling_high_value_of_rows_le_one
    ν left right R a f hf hrow
  have hbound := hlabels.trans (hgap labels)
  have he : pairEnergy ν left right R a f ≤ 1 := by
    by_contra h
    have hneg : 2 * (1 - pairEnergy ν left right R a f) ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hneg] at hbound
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * (1 - pairEnergy ν left right R a f) by linarith)
  have hgs : g ≤ 2 * Real.sqrt (2 * (1 - pairEnergy ν left right R a f)) := by
    linarith
  have hsq := mul_self_le_mul_self hg.le hgs
  nlinarith

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.RoundingKernel =====
section
namespace OAI

section

/-! The alphabet-independent high-value bound for the actual projection
operator. Positive vectors are determinized, padded, and rounded using proved
finite constructions. No rounding or repetition hypothesis is exposed. -/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open scoped BigOperators
open Foundations.Games

noncomputable section

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

private theorem distribution_nonempty {T : Type*} [Fintype T]
    (μ : FiniteDistribution T) : Nonempty T := by
  by_contra h
  have : IsEmpty T := not_nonempty_iff.mp h
  have hz : (∑ t, μ.weight t) = 0 := by simp
  linarith [μ.normalized]

/-- Unit mass form of the Dinur--Steurer positive-vector approximation bound.
The loss is independent of both alphabets and of the auxiliary dimension. -/
theorem vectorEnergy_le_gap_rate [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vectorMass f x ≤ 1)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - g) :
    K.vectorEnergy f ≤ 1 - g ^ 2 / 8 := by
  classical
  let : Nonempty Q₂ := distribution_nonempty K.outer
  let : Nonempty Q₁ := distribution_nonempty
    (K.inner (Classical.choice (inferInstance : Nonempty Q₂)))
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · let : IsEmpty Ω := hΩ
    have hzero : K.vectorEnergy f = 0 := by simp [vectorEnergy]
    rw [hzero]
    have hsq : g * g ≤ (1 : ℝ) * 1 := mul_le_mul hg1 hg1 hg0 (by norm_num)
    nlinarith
  · let : Nonempty Ω := hΩ
    obtain ⟨labels, hdet⟩ := K.exists_vectorEnergy_le_singleLabelVector f hf
    have hnonneg := vectorAmplitude_nonnegative f hf
    have hrow : ∀ x, rowSquareMass (vectorAmplitude f) x ≤ 1 := by
      intro x
      rw [rowSquareMass_vectorAmplitude]
      exact hmass x
    rw [K.vectorEnergy_singleLabelVector] at hdet
    by_cases hg : g = 0
    · subst g
      simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
      let fallback : A₁ := Classical.choice inferInstance
      have hpad := pairEnergy_le_padded K.symmetricDistribution symmetricLeft
        symmetricRight K.symmetricAccept labels (vectorAmplitude f) hnonneg fallback
      have hone := pairEnergy_le_one_of_unit_rows K.symmetricDistribution
        symmetricLeft symmetricRight K.symmetricAccept
        (paddedLabel labels fallback) (paddedAmplitude (vectorAmplitude f))
        (paddedAmplitude_row (vectorAmplitude f) hrow)
      exact hdet.trans (hpad.trans hone)
    · have hgpos : 0 < g := lt_of_le_of_ne hg0 (Ne.symm hg)
      have hscore (a : Q₁ → A₁) :
          partialLabelScore K.symmetricDistribution symmetricLeft symmetricRight
            K.symmetricAccept a ≤ 1 - g := by
        unfold partialLabelScore
        rw [K.symmetric_probability_eq_assignmentEnergy]
        exact (K.assignmentEnergy_le_collisionValue a).trans
          (K.collisionValue_le_value.trans hvalue)
      exact hdet.trans (pairEnergy_le_of_labeling_gap K.symmetricDistribution
        symmetricLeft symmetricRight K.symmetricAccept labels (vectorAmplitude f)
        hnonneg hrow hgpos hscore)

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

end OAI
end

-- ===== ported module: OAI.Computability.UniqueGames.Repetition.TensorAlgebraLemmas =====
section
namespace OAI

section

/-!
Finite-sum tensor factorization used by projection-game collision operators.
No restriction to coordinatewise strategies occurs: `f` below is an arbitrary
function of both input questions and both input answers.
-/

namespace UniqueGamesTheorem.Repetition

open scoped BigOperators

noncomputable section

variable {X A Y B U D Z C I : Type*}
  [Fintype X] [Fintype A] [Fintype U] [Fintype D] [Fintype I]

/-- Apply a finite real kernel. Output indices need no finiteness assumption. -/
def kernelApply (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (y : Y) (b : B) : ℝ :=
  ∑ x, ∑ a, K y b x a * f x a

/-- Independent tensor of two kernels. -/
def tensorKernel (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (yz : Y × Z) (bc : B × C) (xu : X × U) (ad : A × D) : ℝ :=
  K yz.1 bc.1 xu.1 ad.1 * L yz.2 bc.2 xu.2 ad.2

/-- Applying the tensor first applies `L` separately for every fixed input of
`K`, and then applies `K`. This is valid for arbitrary coupled inputs. -/
theorem kernelApply_tensor
    (K : Y → B → X → A → ℝ) (L : Z → C → U → D → ℝ)
    (f : (X × U) → (A × D) → ℝ) (y : Y) (z : Z) (b : B) (c : C) :
    kernelApply (tensorKernel K L) f (y,z) (b,c) =
      kernelApply K (fun x a => kernelApply L (fun u d => f (x,u) (a,d)) z c) y b := by
  classical
  simp only [kernelApply, tensorKernel, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum, mul_assoc]

/-- Summing a family of input functions commutes with the finite operator. -/
theorem kernelApply_sum
    (K : Y → B → X → A → ℝ) (f : I → X → A → ℝ) (y : Y) (b : B) :
    kernelApply K (fun x a => ∑ i, f i x a) y b =
      ∑ i, kernelApply K (f i) y b := by
  classical
  simp only [kernelApply, Finset.mul_sum]
  calc
    (∑ x, ∑ a, ∑ i, K y b x a * f i x a) =
        ∑ x, ∑ i, ∑ a, K y b x a * f i x a := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

theorem kernelApply_smul
    (K : Y → B → X → A → ℝ) (f : X → A → ℝ) (r : ℝ) (y : Y) (b : B) :
    kernelApply K (fun x a => r * f x a) y b = r * kernelApply K f y b := by
  simp only [kernelApply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_left_comm _ _ _

end
end UniqueGamesTheorem.Repetition

end

section

/-! Exact tensor identities for normalized finite projection kernels. -/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ I : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂] [Fintype I]

/-- The coefficient form of the conditional projection operator. -/
def coefficients (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (y : Q₂) (b : A₂) (x : Q₁) (a : A₁) : ℝ :=
  (K.inner y).weight x * if K.accepts x y a b then 1 else 0

theorem apply_eq_kernelApply (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply f y b = kernelApply K.coefficients f y b := by
  classical
  unfold apply kernelApply coefficients
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : K.accepts x y a b = true <;> simp [h]

theorem apply_nonnegative (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (hf : ∀ x a, 0 ≤ f x a) (y : Q₂) (b : A₂) :
    0 ≤ K.apply f y b := by
  apply Finset.sum_nonneg
  intro x _
  apply mul_nonneg ((K.inner y).nonnegative x)
  apply Finset.sum_nonneg
  intro a _
  split
  · exact hf x a
  · exact le_rfl

theorem apply_sum (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : I → Q₁ → A₁ → ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => ∑ i, f i x a) y b = ∑ i, K.apply (f i) y b := by
  simp_rw [apply_eq_kernelApply]
  exact kernelApply_sum _ _ _ _

theorem apply_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) (y : Q₂) (b : A₂) :
    K.apply (fun x a => r * f x a) y b = r * K.apply f y b := by
  simp_rw [apply_eq_kernelApply]
  exact kernelApply_smul _ _ _ _ _

/-- Independent product of the outer and conditional laws. -/
def product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) :
    ProjectionKernel (Q₁ × R₁) (Q₂ × R₂) (A₁ × B₁) (A₂ × B₂) where
  outer := K.outer.product H.outer
  inner q := (K.inner q.1).product (H.inner q.2)
  accepts x y a b := K.accepts x.1 y.1 a.1 b.1 && H.accepts x.2 y.2 a.2 b.2
  projection x y a b b' hb hb' := by
    have h₁ := Bool.and_eq_true_iff.mp hb
    have h₂ := Bool.and_eq_true_iff.mp hb'
    exact Prod.ext (K.projection _ _ _ _ _ h₁.1 h₂.1)
      (H.projection _ _ _ _ _ h₁.2 h₂.2)

theorem coefficients_product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) :
    (K.product H).coefficients = tensorKernel K.coefficients H.coefficients := by
  funext yz bc xu ad
  unfold coefficients product tensorKernel FiniteDistribution.product
  by_cases hk : K.accepts xu.1 yz.1 ad.1 bc.1 = true <;>
    by_cases hh : H.accepts xu.2 yz.2 ad.2 bc.2 = true <;> simp [hk, hh]

/-- Arbitrary product inputs factor through the second game operator. -/
theorem apply_product (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (f : (Q₁ × R₁) → (A₁ × B₁) → ℝ)
    (y : Q₂) (z : R₂) (b : A₂) (c : B₂) :
    (K.product H).apply f (y,z) (b,c) =
      K.apply (fun x a => H.apply (fun u d => f (x,u) (a,d)) z c) y b := by
  simp_rw [apply_eq_kernelApply]
  rw [coefficients_product]
  exact kernelApply_tensor _ _ _ _ _ _ _

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-!
Independent repetitions of the actual conditional projection kernel. The
resulting game has precisely the original game's product question law. A
successor tuple is a reindexed independent product, so collision bounds on the
product apply to unrestricted strategies on whole tuples.
-/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel

open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators

noncomputable section

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]

def repetition (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    ProjectionKernel (Fin n → Q₁) (Fin n → Q₂) (Fin n → A₁) (Fin n → A₂) := by
  classical
  exact
    { outer := K.outer.iid n
      inner := fun y => FiniteDistribution.table (fun i : Fin n => K.inner (y i))
      accepts := fun x y a b => decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)
      projection := by
        intro x y a b b' hb hb'
        simp only [decide_eq_true_eq] at hb hb'
        funext i
        exact K.projection _ _ _ _ _ (hb i) (hb' i) }

@[simp] theorem repetition_accepts_iff (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat)
    (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) :
    (K.repetition n).accepts x y a b = true ↔
      ∀ i, K.accepts (x i) (y i) (a i) (b i) = true := by
  classical
  simp [repetition]

@[simp] theorem toGame_repetition (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.repetition n).toGame = K.toGame.repetition n := by
  classical
  have hq : (K.repetition n).toGame.questions = (K.toGame.repetition n).questions := by
    apply FiniteDistribution.eq_of_weight_eq
    intro q
    change ((∏ i, K.outer.weight (q.2 i)) *
        (∏ i, (K.inner (q.2 i)).weight (q.1 i))) =
      ∏ i, K.outer.weight (q.2 i) * (K.inner (q.2 i)).weight (q.1 i)
    exact Finset.prod_mul_distrib.symm
  change Game.mk (K.repetition n).toGame.questions
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true)) =
    Game.mk (K.toGame.repetition n).questions
      (fun (x : Fin n → Q₁) (y : Fin n → Q₂) (a : Fin n → A₁) (b : Fin n → A₂) =>
        decide (∀ i, K.accepts (x i) (y i) (a i) (b i) = true))
  rw [hq]

theorem eq_of_data_eq {K H : ProjectionKernel Q₁ Q₂ A₁ A₂}
    (houter : K.outer = H.outer) (hinner : K.inner = H.inner)
    (haccepts : K.accepts = H.accepts) : K = H := by
  cases K
  cases H
  cases houter
  cases hinner
  cases haccepts
  rfl

/-- Separate the first coordinate without restricting answer dependence on
any coordinate of the complete local question tuple. -/
theorem repetition_succ (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    K.repetition (n + 1) =
      (K.product (K.repetition n)).reindex
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => Q₂))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₁))
        (Fin.consEquiv (fun _ : Fin (n + 1) => A₂)) := by
  classical
  apply eq_of_data_eq
  · apply FiniteDistribution.eq_of_weight_eq
    intro y
    change (∏ i : Fin (n + 1), K.outer.weight (y i)) =
      K.outer.weight (y 0) * ∏ i : Fin n, K.outer.weight (y i.succ)
    exact Fin.prod_univ_succ _
  · funext y
    apply FiniteDistribution.eq_of_weight_eq
    intro x
    change (∏ i : Fin (n + 1), (K.inner (y i)).weight (x i)) =
      (K.inner (y 0)).weight (x 0) *
        ∏ i : Fin n, (K.inner (y i.succ)).weight (x i.succ)
    exact Fin.prod_univ_succ _
  · funext x y a b
    apply Bool.eq_iff_iff.mpr
    change (decide (∀ i : Fin (n + 1), K.accepts (x i) (y i) (a i) (b i) = true) = true) ↔
      (K.accepts (x 0) (y 0) (a 0) (b 0) &&
        decide (∀ i : Fin n, K.accepts (x i.succ) (y i.succ) (a i.succ) (b i.succ) = true)) = true
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩
    · rintro ⟨hzero, hsucc⟩ i
      exact Fin.cases hzero hsucc i

theorem collisionValue_repetition_succ [Nonempty A₁]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (n : Nat) :
    (K.repetition (n + 1)).collisionValue =
      (K.product (K.repetition n)).collisionValue := by
  rw [repetition_succ, collisionValue_reindex]

theorem collisionValue_repetition_zero_le_one [Nonempty A₁] [Nonempty A₂]
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) :
    (K.repetition 0).collisionValue ≤ 1 :=
  (K.repetition 0).collisionValue_le_one

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
The tensor-domination reduction before the Dinur--Steurer rounding theorem.
Every deterministic strategy for the product gives a nonnegative vector table
for the first kernel. Its energy is exactly the product collision energy, and
each input-question mass is bounded by the second kernel's collision value.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
open scoped BigOperators
noncomputable section

namespace ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]

/-- Apply the second game to a fixed first question and first answer. The
square-root factor changes its weighted output space into counting measure. -/
def tensorSlice (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁))
    (ω : R₂ × B₂) (x : Q₁) (a : A₁) : ℝ :=
  Real.sqrt (H.outer.weight ω.1) *
    H.apply (fun u d => assignment labels (x,u) (a,d)) ω.1 ω.2

omit [Fintype Q₁] [Fintype A₁] in
theorem tensorSlice_nonnegative (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) (a : A₁) :
    0 ≤ H.tensorSlice labels ω x a := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  apply H.apply_nonnegative
  intro u d
  unfold assignment
  split
  · exact zero_le_one
  · exact le_rfl

omit [Fintype Q₁] [Fintype R₁] [Fintype B₁] in
/-- Marginalizing the first label of a deterministic product strategy leaves
the deterministic second-label strategy. -/
theorem sum_assignment_product (labels : (Q₁ × R₁) → (A₁ × B₁))
    (x : Q₁) (u : R₁) (d : B₁) :
    (∑ a, assignment labels (x,u) (a,d)) =
      assignment (fun r => (labels (x,r)).2) u d := by
  classical
  by_cases h : (labels (x,u)).2 = d <;> simp [assignment, Prod.ext_iff, h]

omit [Fintype Q₁] in
theorem tensorSlice_label_mass (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (ω : R₂ × B₂) (x : Q₁) :
    (∑ a, H.tensorSlice labels ω x a) =
      Real.sqrt (H.outer.weight ω.1) *
        H.apply (assignment (fun r => (labels (x,r)).2)) ω.1 ω.2 := by
  unfold tensorSlice
  rw [← Finset.mul_sum, ← apply_sum]
  simp_rw [sum_assignment_product]

omit [Fintype Q₁] in
/-- The fiber mass is an actual collision energy of the second game, not a
free normalization assumption. -/
theorem vectorMass_tensorSlice (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vectorMass (H.tensorSlice labels) x =
      H.assignmentEnergy (fun r => (labels (x,r)).2) := by
  classical
  unfold vectorMass assignmentEnergy energy
  simp_rw [tensorSlice_label_mass, mul_pow]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  rw [Real.sq_sqrt (H.outer.nonnegative y), Finset.mul_sum]

omit [Fintype Q₁] in
theorem vectorMass_tensorSlice_le [Nonempty B₁]
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) (x : Q₁) :
    vectorMass (H.tensorSlice labels) x ≤ H.collisionValue := by
  rw [vectorMass_tensorSlice]
  exact H.assignmentEnergy_le_collisionValue _

/-- Exact Hilbert-norm factorization, with every marginal weight retained. -/
theorem vectorEnergy_tensorSlice (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂)
    (labels : (Q₁ × R₁) → (A₁ × B₁)) :
    K.vectorEnergy (H.tensorSlice labels) = (K.product H).assignmentEnergy labels := by
  classical
  let p := fun y z b c =>
    K.apply (fun x a => H.apply (fun u d => assignment labels (x,u) (a,d)) z c) y b ^ 2
  have hlhs : K.vectorEnergy (H.tensorSlice labels) =
      ∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [vectorEnergy, energy, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change K.outer.weight y *
      (K.apply (fun x a => Real.sqrt (H.outer.weight z) *
        H.apply (fun u d => assignment labels (x,u) (a,d)) z c) y b) ^ 2 = _
    rw [apply_smul, mul_pow, Real.sq_sqrt (H.outer.nonnegative z)]
    exact (mul_assoc _ _ _).symm
  have hrhs : (K.product H).assignmentEnergy labels =
      ∑ y, ∑ z, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
    simp only [assignmentEnergy, energy, product, FiniteDistribution.product,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    exact congrArg (fun r : ℝ => r ^ 2)
      (apply_product K H (assignment labels) y z b c)
  rw [hlhs, hrhs]
  calc
    (∑ z, ∑ c, ∑ y, ∑ b, K.outer.weight y * H.outer.weight z * p y z b c) =
        ∑ z, ∑ y, ∑ b, ∑ c, K.outer.weight y * H.outer.weight z * p y z b c := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

end ProjectionKernel
end
end UniqueGamesTheorem.Repetition

end

section

/-! Homogeneous normalization for finite nonnegative vector assignments. -/

namespace UniqueGamesTheorem.Repetition.ProjectionKernel
open scoped BigOperators
noncomputable section

variable {Q₁ Q₂ A₁ A₂ Ω : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂] [Fintype Ω]

omit [Fintype Q₁] in
theorem vectorMass_smul (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) (x : Q₁) :
    vectorMass (fun ω x a => r * f ω x a) x = r ^ 2 * vectorMass f x := by
  unfold vectorMass
  simp_rw [← Finset.mul_sum, mul_pow]
  exact (Finset.mul_sum _ _ _).symm

theorem energy_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Q₁ → A₁ → ℝ) (r : ℝ) :
    K.energy (fun x a => r * f x a) = r ^ 2 * K.energy f := by
  unfold energy
  simp_rw [apply_smul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro b _
  exact mul_left_comm _ _ _

theorem vectorEnergy_smul (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (r : ℝ) :
    K.vectorEnergy (fun ω x a => r * f ω x a) = r ^ 2 * K.vectorEnergy f := by
  unfold vectorEnergy
  simp_rw [energy_smul]
  exact (Finset.mul_sum _ _ _).symm

omit [Fintype Q₁] in
theorem entry_eq_zero_of_vectorMass_nonpositive
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vectorMass f x ≤ 0) (ω : Ω) (x : Q₁) (a : A₁) :
    f ω x a = 0 := by
  classical
  have hsquare : (∑ b, f ω x b) ^ 2 ≤ vectorMass f x :=
    Finset.single_le_sum (fun τ _ => sq_nonneg (∑ b, f τ x b)) (Finset.mem_univ ω)
  have hsum : ∑ b, f ω x b = 0 := by
    nlinarith [hmass x, sq_nonneg (∑ b, f ω x b)]
  have hentry : f ω x a ≤ ∑ b, f ω x b :=
    Finset.single_le_sum (fun b _ => hf ω x b) (Finset.mem_univ a)
  rw [hsum] at hentry
  exact le_antisymm hentry (hf ω x a)

theorem vectorEnergy_eq_zero_of_mass_nonpositive
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (f : Ω → Q₁ → A₁ → ℝ) (hf : ∀ ω x a, 0 ≤ f ω x a)
    (hmass : ∀ x, vectorMass f x ≤ 0) : K.vectorEnergy f = 0 := by
  have hfzero : f = fun _ _ _ => 0 := by
    funext ω x a
    exact entry_eq_zero_of_vectorMass_nonpositive f hf hmass ω x a
  rw [hfzero]
  simp [vectorEnergy, energy, apply]

/-- A unit-mass estimate extends to any nonnegative mass bound, including
zero. The hypothesis is precisely the unit-mass analytic estimate being
normalized; the normalization itself assumes no repetition bound. -/
theorem vectorEnergy_le_of_unit_bound
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) (ρ C : ℝ)
    (unit_bound : ∀ f : Ω → Q₁ → A₁ → ℝ,
      (∀ ω x a, 0 ≤ f ω x a) → (∀ x, vectorMass f x ≤ 1) → K.vectorEnergy f ≤ ρ)
    (hC : 0 ≤ C) (f : Ω → Q₁ → A₁ → ℝ)
    (hf : ∀ ω x a, 0 ≤ f ω x a) (hmass : ∀ x, vectorMass f x ≤ C) :
    K.vectorEnergy f ≤ ρ * C := by
  rcases eq_or_lt_of_le hC with hzero | hpositive
  · have hCzero : C = 0 := hzero.symm
    subst C
    rw [K.vectorEnergy_eq_zero_of_mass_nonpositive f hf hmass, mul_zero]
  · have hsqrt : 0 ≤ (Real.sqrt C)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg C)
    have hscale : ((Real.sqrt C)⁻¹) ^ 2 = C⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hC]
    have hnorm : ∀ x, vectorMass (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a) x ≤ 1 := by
      intro x
      rw [vectorMass_smul, hscale]
      have h := mul_le_mul_of_nonneg_left (hmass x) (inv_nonneg.mpr hC)
      simpa [ne_of_gt hpositive] using h
    have hbound := unit_bound (fun ω x a => (Real.sqrt C)⁻¹ * f ω x a)
      (fun ω x a => mul_nonneg hsqrt (hf ω x a)) hnorm
    rw [vectorEnergy_smul, hscale] at hbound
    have h := mul_le_mul_of_nonneg_left hbound hC
    simpa [← mul_assoc, ne_of_gt hpositive, mul_comm C ρ] using h

end
end UniqueGamesTheorem.Repetition.ProjectionKernel

end

section

/-!
Alphabet-independent repetition of ordinary finite projection games.

The game is the actual finite question distribution and its local acceptance
predicate. The proof bounds nonnegative vector assignments by finite
thresholding and correlated sampling, factors each unrestricted product
strategy through that bound, and iterates the resulting collision contraction.
No repetition bound, decoder certificate, or alphabet-size budget is a premise.

The deterministic-predicate game interface permits arbitrary real question
weights. Distinct hidden constraints on the same question pair are not encoded
by this interface. Both v2 uses have a unique predicate for each question pair:
the distinct-position equation--variable game and the final simple graph.
-/

namespace UniqueGamesTheorem.Repetition
open UniqueGamesTheorem.Foundations.Games
noncomputable section

namespace ProjectionKernel
variable {Q₁ Q₂ A₁ A₂ R₁ R₂ B₁ B₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Fintype R₁] [Fintype R₂] [Fintype B₁] [Fintype B₂]
  [Nonempty A₁] [Nonempty A₂] [Nonempty B₁] [Nonempty B₂]

omit [Nonempty B₂] in
theorem collisionValue_product_le_gap_rate
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂)
    (H : ProjectionKernel R₁ R₂ B₁ B₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) :
    (K.product H).collisionValue ≤ (1 - gap ^ 2 / 8) * H.collisionValue := by
  apply ((K.product H).collisionValue_le_iff _).2
  intro labels
  rw [← vectorEnergy_tensorSlice]
  apply K.vectorEnergy_le_of_unit_bound (1 - gap ^ 2 / 8) H.collisionValue
    (fun f hf hmass => K.vectorEnergy_le_gap_rate f hf hmass hgap₀ hgap₁ hvalue)
    H.collisionValue_nonneg (H.tensorSlice labels)
    (H.tensorSlice_nonnegative labels) (H.vectorMass_tensorSlice_le labels)

theorem repetition_value_le_dsRate
    (K : ProjectionKernel Q₁ Q₂ A₁ A₂) {gap : ℝ}
    (hgap₀ : 0 ≤ gap) (hgap₁ : gap ≤ 1)
    (hvalue : K.toGame.value ≤ 1 - gap) (n : ℕ) :
    (K.toGame.repetition n).value ≤ dsRate gap ^ n := by
  have hstep : ∀ m, (K.repetition (m + 1)).collisionValue ≤
      (1 - gap ^ 2 / 8) * (K.repetition m).collisionValue := by
    intro m
    rw [K.collisionValue_repetition_succ]
    exact K.collisionValue_product_le_gap_rate (K.repetition m) hgap₀ hgap₁ hvalue
  have h := rate_of_squared_collision_recurrence hgap₀ hgap₁
    (fun m => (K.repetition m).collisionValue)
    (fun m => (K.repetition m).toGame.value)
    K.collisionValue_repetition_zero_le_one hstep
    (fun m => (K.repetition m).value_sq_le_collisionValue) n
  simpa only [toGame_repetition] using h

end ProjectionKernel

variable {Q₁ Q₂ A₁ A₂ : Type*}
  [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
  [Nonempty A₁] [Nonempty A₂]

/-- The v2 projection-repetition estimate, including the empty product.
The repetition exponent is independent of all question and answer cardinalities. -/
theorem projection_repetition_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    {gap : ℝ} (hgap₀ : 0 < gap) (hgap₁ : gap < 1)
    (hvalue : G.value ≤ 1 - gap) :
    (G.repetition n).value ≤ (1 - gap ^ 2 / 16) ^ n := by
  have h := (kernelOfGame G hG).repetition_value_le_dsRate hgap₀.le hgap₁.le
    (by simpa only [kernelOfGame_value] using hvalue) n
  simpa only [toGame_kernelOfGame, dsRate] using h

theorem final_repetition_value
    (G : Game Q₁ Q₂ A₁ A₂) (hG : IsProjection G) (n : ℕ)
    (hvalue : G.value ≤ 1 - (1 : ℝ) / 800) :
    (G.repetition n).value ≤ (1 - (1 : ℝ) / 10240000) ^ n := by
  have h := projection_repetition_value G hG n
    (gap := (1 : ℝ) / 800) (by norm_num) (by norm_num) hvalue
  norm_num at h ⊢
  exact h

end
end UniqueGamesTheorem.Repetition

end

end OAI
end

-- ===== bridge: raw Dinur-Steurer repetition bound from the ported OpenAI theorem =====
/-! Bridge: the raw Dinur-Steurer repetition bound (hypothesis H1 of open PR 131219 by pmcao) from the ported
OpenAI theorem OAI.UniqueGamesTheorem.Repetition.final_repetition_value. -/
namespace UGBridgeDS

/-- Dinur-Steurer parallel repetition for projection games, raw form (verbatim statement of H1). -/
def DS_H1 : Prop :=
  ∀ (Q₁ Q₂ A₁ A₂ : Type) [Fintype Q₁] [Fintype Q₂] [Fintype A₁] [Fintype A₂]
    [Nonempty A₁] [Nonempty A₂] (w : Q₁ × Q₂ → ℝ) (hw0 : ∀ p, 0 ≤ w p)
    (hw1 : ∑ p, w p = 1) (acc : Q₁ → Q₂ → A₁ → A₂ → Bool)
    (hproj : ∀ x y a b b', acc x y a b = true → acc x y a b' = true → b = b')
    (t : ℕ),
    (∀ (f : Q₁ → A₁) (g : Q₂ → A₂),
      ∑ p, w p * (if acc p.1 p.2 (f p.1) (g p.2) then (1 : ℝ) else 0) ≤ 1 - 1 / 800) →
    ∀ (fs : (Fin t → Q₁) → (Fin t → A₁)) (gs : (Fin t → Q₂) → (Fin t → A₂)),
      ∑ X, ∑ Y, (∏ i, w (X i, Y i)) *
        (if ∀ i, acc (X i) (Y i) (fs X i) (gs Y i) then (1 : ℝ) else 0) ≤
        (1 - 1 / 10240000) ^ t

open OAI.UniqueGamesTheorem.Foundations.Games in
theorem ds_H1 : DS_H1 := by
  intro Q₁ Q₂ A₁ A₂ _ _ _ _ _ _ w hw0 hw1 acc hproj t hbase fs gs
  let G : Game Q₁ Q₂ A₁ A₂ := { questions := ⟨w, hw0, hw1⟩, accepts := acc }
  have hP : OAI.UniqueGamesTheorem.Repetition.IsProjection G := hproj
  have hv : G.value ≤ 1 - (1 : ℝ) / 800 := by
    rw [Game.value_le_iff]
    rintro ⟨f, g⟩
    have := hbase f g
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this
  have h1 := OAI.UniqueGamesTheorem.Repetition.final_repetition_value G hP t hv
  have h2 := (Game.success_le_value (G.repetition t) (fs, gs)).trans h1
  have heq : (G.repetition t).success (fs, gs) = ∑ X, ∑ Y, (∏ i, w (X i, Y i)) *
        (if ∀ i, acc (X i) (Y i) (fs X i) (gs Y i) then (1 : ℝ) else 0) := by
    unfold Game.success Game.repetition
    simp only [FiniteDistribution.probability, FiniteDistribution.transport,
      FiniteDistribution.iid, Game.wins]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    simp only [mul_ite, mul_one, mul_zero, decide_eq_true_eq]
    rfl
  rw [← heq]
  simpa using h2

end UGBridgeDS
end OMAProof.DS

-- ===== merged leaf proof wp-unique-games-conjecture.R1.H1 (Cook-Levin to 3-Coloring) =====
namespace OMAProof.Leaf_R1_H1
/- Proof of wp-unique-games-conjecture.R1.H1 (NP-hardness of 3-Coloring on n*n adjacency matrices).
Includes code adapted from OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6
(The Unique Games Theorem / bin-packing Cook-Levin development), used under the Apache License 2.0. -/
-- Compact
section
namespace Compact
open Turing
variable {K : Type} [DecidableEq K]
abbrev Store (K : Type) := K → List Bool
inductive Cmd (K : Type) where
 | push (k : K) (b : Bool)
 | pop (k : K)
 | seq (p q : Cmd K)
 | test (k : K) (f : Option Bool → Bool) (p q : Cmd K)
 | loop (k : K) (f : Option Bool → Bool) (p : Cmd K)
namespace Cmd
inductive Run : Cmd K → Store K → Store K → Nat → Type where
 | push : Run (.push k b) s (Function.update s k (b :: s k)) 1
 | pop : Run (.pop k) s (Function.update s k (s k).tail) 1
 | seq : Run p s t n → Run q t u m → Run (.seq p q) s u (m+n)
 | yes : f (s k).head? = true → Run p s t n → Run (.test k f p q) s t (n+1)
 | no : f (s k).head? = false → Run q s t n → Run (.test k f p q) s t (n+1)
 | stop : f (s k).head? = false → Run (.loop k f p) s s 1
 | more : f (s k).head? = true → Run p s t n → Run (.loop k f p) t u m → Run (.loop k f p) s u (m+n+1)

def Lab : Cmd K → Type
 | .push .. | .pop .. => Unit
 | .seq p q => Lab p ⊕ Lab q
 | .test _ _ p q => Option (Lab p ⊕ Lab q)
 | .loop _ _ p => Option (Lab p)
noncomputable instance fintypeLab (p : Cmd K) : Fintype p.Lab := by
 induction p <;> dsimp [Lab] <;> infer_instance

def entry : (p : Cmd K) → p.Lab
 | .push .. | .pop .. => ()
 | .seq p _ => .inl p.entry
 | .test .. | .loop .. => none
abbrev St (L : Type) := TM2.Stmt (fun _ : K => Bool) L Bool
private def jump {L : Type} : Option L → St (K := K) L
 | none => .halt
 | some l => .goto (fun _ => l)
private def condAt {L : Type} (k : K) (f : Option Bool → Bool) (yes no : Option L) : St (K := K) L :=
 .peek k (fun _ b => f b) (.branch id (.load (fun _ => false) (jump yes)) (.load (fun _ => false) (jump no)))

def code {L : Type} : (p : Cmd K) → (p.Lab → L) → Option L → p.Lab → St (K := K) L
 | .push k b, _, out, _ => .push k (fun _ => b) (jump out)
 | .pop k, _, out, _ => .pop k (fun s _ => s) (jump out)
 | .seq p q, e, out, .inl i => code p (e ∘ Sum.inl) (some (e (.inr q.entry))) i
 | .seq _ q, e, out, .inr i => code q (e ∘ Sum.inr) out i
 | .test k f p q, e, _, none => condAt k f (some (e (some (.inl p.entry)))) (some (e (some (.inr q.entry))))
 | .test _ _ p _, e, out, some (.inl i) => code p (fun i => e (some (.inl i))) out i
 | .test _ _ _ q, e, out, some (.inr i) => code q (fun i => e (some (.inr i))) out i
 | .loop k f p, e, out, none => condAt k f (some (e (some p.entry))) out
 | .loop _ _ p, e, _, some i => code p (fun i => e (some i)) (some (e none)) i

private theorem jump_step {L : Type} (o : Option L) (s : Store K) : TM2.stepAux (jump o) false s = ⟨o,false,s⟩ := by cases o <;> rfl
private theorem cond_step {L : Type} (a b : Option L) (s : Store K) (k : K) (f : Option Bool → Bool) :
 TM2.stepAux (condAt k f a b) false s = ⟨if f (s k).head? then a else b,false,s⟩ := by
 cases h : f (s k).head? <;> simp [condAt,TM2.stepAux,h,jump_step]
private def once {L : Type} (M : L → St (K := K) L) {a b : TM2.Cfg (fun _ : K => Bool) L Bool} (h : TM2.step M a = some b) : StateTransition.EvalsToInTime (TM2.step M) a (some b) 1 := ⟨⟨1,h⟩,le_rfl⟩

private abbrev Cfg (K L : Type) := TM2.Cfg (fun _ : K => Bool) L Bool
private def cf {L : Type} (l : Option L) (s : Store K) : Cfg K L := ⟨l,false,s⟩
noncomputable def Run.sound {p : Cmd K} {s t : Store K} {n : Nat} (r : Run p s t n) {L : Type} (M : L → St (K := K) L) (e : p.Lab → L) (o : Option L) (h : ∀ i, M (e i) = p.code e o i) : StateTransition.EvalsToInTime (TM2.step M) (cf (some (e p.entry)) s) (some (cf o t)) n := by
 induction r generalizing o with
 | push | pop => apply once; simp only [cf,TM2.step,h,code,TM2.stepAux,jump_step]
 | seq _ _ ih jh => exact StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (ih (e ∘ Sum.inl) _ (fun i => h (.inl i))) (jh (e ∘ Sum.inr) o (fun i => h (.inr i)))
 | yes hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inl i))) o (fun i => h (some (.inl i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | no hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inr i))) o (fun i => h (some (.inr i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | stop hit => apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | more hit _ _ ih jh =>
   have body := ih (fun i => e (some i)) (some (e none)) (fun i => h (some i))
   have rest := jh e o h
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ body rest)
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]

noncomputable def machine [Fintype K] (p : Cmd K) (i o : K) : FinTM2 where
 K := K
 k₀ := i
 k₁ := o
 Γ := fun _ => Bool
 Λ := p.Lab
 main := p.entry
 σ := Bool
 initialState := false
 m := p.code id none

def singleStack (k : K) (xs : List Bool) : Store K := fun j => if j = k then xs else []
noncomputable def realizes [Fintype K] (p : Cmd K) (i o : K) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (time : Polynomial Nat)
 (runs : ∀ a, Σ n, Run p (singleStack i (ea a)) (singleStack o (eb (f a))) n ×' (n ≤ time.eval (ea a).length)) : TM2ComputableInPolyTime ea eb f where
 tm := machine p i o
 inputAlphabet := Equiv.refl _
 outputAlphabet := Equiv.refl _
 time := time
 outputsFun a := by
   obtain ⟨n,r,hn⟩ := runs a
   have ex := r.sound (p.code id none) id none (fun _ => rfl)
   have start : initList (machine p i o) (ea a) = cf (some p.entry) (singleStack i (ea a)) := by
     rfl
   have done : haltList (machine p i o) (eb (f a)) = cf (none : Option p.Lab) (singleStack o (eb (f a))) := by
     rfl
   change StateTransition.EvalsToInTime _ (initList (machine p i o) ((ea a).map id)) (some (haltList (machine p i o) ((eb (f a)).map id))) _
   erw [show ((ea a).map (id : Bool → Bool)) = ea a from List.map_id _, show ((eb (f a)).map (id : Bool → Bool)) = eb (f a) from List.map_id _,start,done]
   exact ⟨ex.toEvalsTo,ex.steps_le_m.trans hn⟩
end Cmd
end Compact
end

-- Countdown
section
namespace Compact.Reg
open Compact.Cmd
variable {J S : Type} [DecidableEq J]
-- Loop counter is snapshotted before entry; the body preserves this counter.
-- 'repr n s' includes all live outer counters and the caller's frame.
noncomputable def countdown (k : J) (body : Cmd J) (step : S → S) (work : S → Nat)
 (repr : Nat → S → Store J) (C : Nat) (hC : 2 ≤ C)
 (count : ∀ n s, repr n s k = List.replicate n true)
 (frame : ∀ n s, Function.update (repr (n+1) s) k (List.replicate n true) = repr n s)
 (iter : ∀ n s, Σ m, Run body (repr n s) (repr n (step s)) m ×' (work s*C+m+2 ≤ work (step s)*C))
 (n : Nat) (s : S) : Σ m, Run (.loop k Option.isSome (.seq (.pop k) body)) (repr n s) (repr 0 (step^[n] s)) m ×' (work s*C+m ≤ work (step^[n] s)*C+1) := by
 induction n generalizing s with
 | zero => exact ⟨1,Run.stop (by simp [count]),by simp⟩
 | succ n ih =>
   have pop : Run (.pop k) (repr (n+1) s) (repr n s) 1 := by
     have h := Run.pop (k := k) (s := repr (n+1) s)
     simpa [count,List.replicate_succ,frame] using h
   obtain ⟨a,ra,ha⟩ := iter n s
   obtain ⟨b,rb,hb⟩ := ih (step s)
   refine ⟨_,Run.more (by simp [count,List.replicate_succ]) (Run.seq pop ra) rb,?_⟩
   rw [Function.iterate_succ_apply]; omega
end Compact.Reg
end

-- Registers
section
namespace Compact.Reg
inductive P (K : Type) where
 | zero (r : K) | inc (r : K) | dec (r : K) | len (r : K) | read (dst idx : K) | emit (r : K)
 | seq (a b : P K) | branch (r : K) (yes no : P K) | repeatN (r : K) (body : P K)
structure S (K : Type) where
 reg : K → Nat
 words : List Nat
 work : Nat
namespace S
def init : S K := ⟨fun _ => 0, [], 0⟩
def tick (s : S K) (n : Nat) : S K := {s with work := s.work+n}
def put [DecidableEq K] (s : S K) (r : K) (v cost : Nat) : S K := ⟨Function.update s.reg r v,s.words,s.work+cost⟩
end S
variable {K : Type} [DecidableEq K]
def P.exec (x : List Bool) : P K → S K → S K
 | .zero r,s => s.put r 0 (1+s.reg r)
 | .inc r,s => s.put r (s.reg r+1) 1
 | .dec r,s => s.put r (s.reg r-1) 1
 | .len r,s => s.put r x.length (1+s.reg r+x.length)
 | .read d i,s => s.put d (if x[s.reg i]?.getD false then 1 else 0) (1+s.reg d+s.reg i+x.length)
 | .emit r,s => ⟨s.reg,s.words++[s.reg r],s.work+(1+s.reg r)⟩
 | .seq a b,s => b.exec x (a.exec x s)
 | .branch r a b,s => if s.reg r ≠ 0 then a.exec x (s.tick 1) else b.exec x (s.tick 1)
 | .repeatN r b,s => (fun t => (b.exec x t).tick 1)^[s.reg r] (s.tick (1+s.reg r))
end Compact.Reg
end

-- RegCompiler
section
namespace Compact.Reg
open Cmd
variable {K J : Type} [DecidableEq K] [DecidableEq J]
-- The counter bank holds snapshots of outer loops. A program at level d
-- may use slots < d, provided those slots are initially empty.
abbrev Bank (N : Nat) := Fin N → Nat
structure Layout (K J : Type) [DecidableEq K] [DecidableEq J] (N : Nat) where
 C : Nat
 scale : 2 ≤ C
 reg : K → J
 slot : Fin N → J
 repr : List Bool → Bank N → S K → Store J
 headR : ∀ x f s k, repr x f s (reg k) = List.replicate (s.reg k) true
 headL : ∀ x f s i, repr x f s (slot i) = List.replicate (f i) true
 updateL : ∀ x f s i n, Function.update (repr x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s
 tick : ∀ x f s n, repr x f (s.tick n) = repr x f s
 snapshot : Fin N → K → Cmd J
 snapRun : ∀ x f s i k, f i = 0 → Σ n, Run (snapshot i k) (repr x f s) (repr x (Function.update f i (s.reg k)) s) n ×' (n+1 ≤ (1+s.reg k)*C)
structure Sim {N : Nat} (L : Layout K J N) (d : Nat) (p : P K) where
 code : Cmd J
 sound : ∀ x f s, (∀ i : Fin N, i.val < d → f i = 0) → Σ n, Run code (L.repr x f s) (L.repr x f (p.exec x s)) n ×' (s.work*L.C+n ≤ (p.exec x s).work*L.C)
namespace Sim
variable {N d : Nat} {L : Layout K J N} {a b : P K}
def seq (A : Sim L d a) (B : Sim L d b) : Sim L d (.seq a b) where
 code := .seq A.code B.code
 sound x f s h := by
   obtain ⟨n,r,u⟩ := A.sound x f s h
   obtain ⟨m,t,v⟩ := B.sound x f _ h
   exact ⟨_,Run.seq r t,by change _ ≤ (b.exec x (a.exec x s)).work*L.C; omega⟩
def branch (k : K) (A : Sim L d a) (B : Sim L d b) : Sim L d (.branch k a b) where
 code := .test (L.reg k) Option.isSome A.code B.code
 sound x f s h := by
   have C := L.scale
   by_cases hk : s.reg k = 0
   · obtain ⟨m,t,v⟩ := B.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_true_eq_false,if_false]
     exact ⟨_,Run.no (by simp [L.headR,hk]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
   · obtain ⟨m,t,v⟩ := A.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_false_eq_true,if_true]
     exact ⟨_,Run.yes (by obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [L.headR,hz,List.replicate_succ]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
noncomputable def repeatN (k : K) (hd : d < N) (B : Sim L d b) : Sim L (d+1) (.repeatN k b) where
 code := .seq (L.snapshot ⟨d,hd⟩ k) (.loop (L.slot ⟨d,hd⟩) Option.isSome (.seq (.pop (L.slot ⟨d,hd⟩)) B.code))
 sound x f s h := by
   let i : Fin N := ⟨d,hd⟩
   let R := fun n t => L.repr x (Function.update f i n) t
   let step := fun t => (b.exec x t).tick 1
   have hi : f i = 0 := h i (by simp [i])
   have upd0 : Function.update f i 0 = f := by rw [← hi,Function.update_eq_self]
   have iter n t : Σ m, Run B.code (R n t) (R n (step t)) m ×' (t.work*L.C+m+2 ≤ (step t).work*L.C) := by
     obtain ⟨m,r,v⟩ := B.sound x (Function.update f i n) t (by intro j hj; rw [Function.update_of_ne (show j ≠ i by intro e; subst j; exact (Nat.lt_irrefl d) hj)]; exact h j (by omega))
     have C := L.scale
     exact ⟨m,by simpa [R,step,L.tick] using r,by simp only [step,S.tick,Nat.add_mul,one_mul]; omega⟩
   let s' := s.tick (1+s.reg k)
   obtain ⟨m,r,hm⟩ := countdown (L.slot i) B.code step S.work R L.C L.scale (by simp [R,L.headL]) (by simp [R,L.updateL,Function.update_idem]) iter (s.reg k) s'
   obtain ⟨n,t,hn⟩ := L.snapRun x f s i k hi
   simp only [R,s',L.tick,upd0] at r
   refine ⟨_,Run.seq t r,?_⟩
   change _ ≤ (step^[s.reg k] s').work*L.C
   simp only [s',S.tick,Nat.add_mul] at hm hn ⊢
   omega
end Sim
structure Base {N : Nat} (L : Layout K J N) where
 zero : ∀ d k, Sim L d (.zero k)
 inc : ∀ d k, Sim L d (.inc k)
 dec : ∀ d k, Sim L d (.dec k)
 len : ∀ d k, Sim L d (.len k)
 read : ∀ d k i, Sim L d (.read k i)
 emit : ∀ d k, Sim L d (.emit k)
def P.depth : P K → Nat
 | .seq a b | .branch _ a b => max a.depth b.depth
 | .repeatN _ b => b.depth + 1
 | _ => 0
noncomputable def compile {N : Nat} {L : Layout K J N} (B : Base L) (p : P K) : ∀ d, p.depth ≤ d → d ≤ N → Sim L d p := by
 induction p with
 | zero k => exact fun d _ _ => B.zero d k
 | inc k => exact fun d _ _ => B.inc d k
 | dec k => exact fun d _ _ => B.dec d k
 | len k => exact fun d _ _ => B.len d k
 | read k i => exact fun d _ _ => B.read d k i
 | emit k => exact fun d _ _ => B.emit d k
 | seq a b A B => exact fun d h H => (A d ((le_max_left ..).trans h) H).seq (B d ((le_max_right ..).trans h) H)
 | branch k a b A B => exact fun d h H => Sim.branch k (A d ((le_max_left ..).trans h) H) (B d ((le_max_right ..).trans h) H)
 | repeatN k b B =>
   rintro (_|d) h H <;> simp only [P.depth] at h
   · omega
   · exact Sim.repeatN k (by omega) (B d (by omega) (by omega))
end Compact.Reg
end

-- OAI.Computability.BinPacking.Model
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

end BinPackingGames.Foundations.Complexity

namespace BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing

def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

namespace BinPackingGames.Foundations.Complexity.CookLevin

def pairBits (input : List Bool × List Bool) : List Bool :=
  encodeWord input.1.length ++ input.1 ++ input.2

structure NPVerifier where
  witnessBound : Polynomial Nat
  verify : (List Bool × List Bool) → Bool
  computation : Turing.TM2ComputableInPolyTime pairBits (fun bit => [bit]) verify
  finiteAlphabet : (k : computation.tm.K) → Fintype (computation.tm.Γ k)

def NPVerifier.Accepts (verifier : NPVerifier) (input : List Bool) : Prop :=
  ∃ witness : List Bool,
    witness.length ≤ verifier.witnessBound.eval input.length ∧
    verifier.verify (input, witness) = true

def InNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : NPVerifier, ∀ input, language input ↔ verifier.Accepts input

end BinPackingGames.Foundations.Complexity.CookLevin

end
end OAI
end

-- OAI.Computability.BinPacking.Reductions.Target
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Target

structure Literal («variables» : Nat) where
  variableIndex : Fin «variables»
  positive : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (literal : Literal n) (assignment : Fin n → Bool) : Bool :=
  if literal.positive then assignment literal.variableIndex else !(assignment literal.variableIndex)

abbrev Clause («variables» : Nat) := Vector (Literal «variables») 3

def Clause.eval {n : Nat} (clause : Clause n) (assignment : Fin n → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

structure Formula where
  «variables» : Nat
  clauses : List (Clause «variables»)

def Formula.Satisfiable (formula : Formula) : Prop :=
  ∃ assignment : Fin formula.variables → Bool,
    ∀ clause ∈ formula.clauses, clause.eval assignment = true

end BinPackingGames.Foundations.Target
end OAI
end

-- OAI.Computability.BinPacking.Computation.Machine
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Complexity

section

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

open Target

def literalWords {n : Nat} (literal : Literal n) : List Nat :=
  [literal.variableIndex.val, if literal.positive then 1 else 0]

def clauseWords {n : Nat} (clause : Clause n) : List Nat :=
  literalWords clause[0] ++ literalWords clause[1] ++ literalWords clause[2]

def formulaWords (formula : Formula) : List Nat :=
  [formula.variables, formula.clauses.length] ++ formula.clauses.flatMap clauseWords

def formulaBits (formula : Formula) : List Bool := encodeWords (formulaWords formula)

end
end BinPackingGames.Foundations.Complexity
end OAI
end

-- Emit
section
namespace Compact.Emit
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K]
-- Move one bit selected by the source head, and advance the source stack.
def moveOne (i o : K) : Cmd K := .seq (.test i (· == some true) (.push o true) (.push o false)) (.pop i)
def reverseOnto (i o : K) : Cmd K := .loop i Option.isSome (moveOne i o)
private abbrev upd (s : Store K) (k : K) (xs : List Bool) := Function.update s k xs
noncomputable def moveRun {i o : K} (h : i ≠ o) (b : Bool) (xs : List Bool) (s : Store K) (hin : s i = b :: xs) :
 Run (moveOne i o) s (upd (upd s o (b :: s o)) i xs) 3 := by
 have a : Run (.test i (· == some true) (.push o true) (.push o false)) s (upd s o (b :: s o)) 2 := by
   cases b
   · exact Run.no (by simp [hin]) Run.push
   · exact Run.yes (by simp [hin]) Run.push
 have z := Run.seq a (Run.pop (k := i))
 simpa [moveOne,upd,Function.update_of_ne h,hin] using z

noncomputable def reverseRun {i o : K} (h : i ≠ o) (s : Store K) (xs ys : List Bool) :
 Run (reverseOnto i o) (upd (upd s o ys) i xs) (upd (upd s o (xs.reverse ++ ys)) i []) (4*xs.length+1) := by
 induction xs generalizing ys with
 | nil => exact Run.stop (by simp [upd])
 | cons b xs ih =>
   let t := upd (upd s o ys) i (b :: xs)
   have m := moveRun h b xs t (by simp [t,upd])
   have E : upd (upd t o (b :: t o)) i xs = upd (upd s o (b :: ys)) i xs := by
     funext j; by_cases a : j = i <;> by_cases c : j = o <;> simp_all [upd,t,Function.update]
   rw [E] at m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,upd]) m (ih (b::ys))
   simpa [reverseOnto,t,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc] using r

-- Emit a unary word without consuming the counter that supplied its length.
def spread (i o w : K) : Cmd K := .loop i Option.isSome (.seq (.pop i) (.seq (.push o true) (.push w true)))
private def at3 (s : Store K) (i o w : K) (xs ys zs : List Bool) := upd (upd (upd s i xs) o ys) w zs
noncomputable def spreadRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (xs ys zs : List Bool) :
 Run (spread i o w) (at3 s i o w xs ys zs) (at3 s i o w [] (List.replicate xs.length true ++ ys) (List.replicate xs.length true ++ zs)) (4*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [at3,upd,hi,hw])
 | cons b xs ih =>
   let t := at3 s i o w (b::xs) ys zs
   have m := Run.seq (Run.pop (s := t) (k := i)) (Run.seq (Run.push (k := o) (b := true)) (Run.push (k := w) (b := true)))
   have e : ∀ {n} {u : Store K}, Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t u n → u = at3 s i o w xs (true::ys) (true::zs) := by
     intro n u r; cases r with | seq a d => cases a; cases d with | seq b c => cases b; cases c; funext j; by_cases H : j = i <;> by_cases J : j = o <;> by_cases T : j = w <;> simp_all [upd,at3,t,Function.update]
   have m' : Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t (at3 s i o w xs (true::ys) (true::zs)) 3 := e m ▸ m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,at3,upd,hi,hw]) m' (ih (true::ys) (true::zs))
   simpa [spread,t,Nat.mul_add,Nat.add_assoc,List.replicate_succ',List.append_assoc] using r

def word (i o w : K) : Cmd K := .seq (.push o false) (.seq (spread i o w) (reverseOnto w i))
noncomputable def wordRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (n : Nat) (ys : List Bool) :
 Run (word i o w) (at3 s i o w (List.replicate n true) ys []) (at3 s i o w (List.replicate n true) (encodeWord n ++ ys) []) (8*n+3) := by
   let xs := List.replicate n true
   have swap (j : K) (a b c : List Bool) : at3 s i o w a b c j = (upd (upd (upd s o b) i a) w c) j := by
     by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have hpush : upd (at3 s i o w xs ys []) o (false :: at3 s i o w xs ys [] o) = at3 s i o w xs (false::ys) [] := by
     funext j; by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have a := Run.push (s := at3 s i o w xs ys []) (k := o) (b := false)
   change Run _ _ (upd _ _ _) _ at a; rw [hpush] at a
   have b := spreadRun hi hw ho s xs (false::ys) []
   let out := encodeWord n ++ ys
   have c := reverseRun hw.symm (upd s o out) xs []
   have ec (a c : List Bool) : upd (upd (upd s o out) i a) w c = at3 s i o w a out c := (funext (fun j => swap j a out c)).symm
   simp only [ec,List.reverse_replicate,List.append_nil,xs,List.length_replicate] at c
   simp only [xs,List.length_replicate,List.append_nil] at b
   have outEq : out = List.replicate n true ++ false :: ys := by simp [out,encodeWord,List.append_assoc]
   rw [outEq] at c
   have d := Run.seq a (Run.seq b c)
   convert d using 1 <;> simp [out,word,xs,encodeWord,List.append_assoc] <;> omega
end Compact.Emit
end

-- Cleanup
section
open Compact.Cmd
namespace Compact.Cleanup
variable {K : Type} [DecidableEq K]
theorem growth {s t : Store K} {p : Cmd K} {n : Nat} (r : Run p s t n) (i : K) : (t i).length ≤ (s i).length+n := by
 induction r with
 | push => simp [Function.update]; split <;> simp_all
 | pop => simp [Function.update]; split <;> simp_all <;> omega
 | seq _ _ a b => omega
 | stop _ => omega
 | yes _ _ h | no _ _ h => omega
 | more _ _ _ h g => omega

def clear (k : K) : Cmd K := .loop k Option.isSome (.pop k)
noncomputable def clearRun (k : K) (s : Store K) (xs : List Bool) : Run (clear k) (Function.update s k xs) (Function.update s k []) (2*xs.length+1) := by
 induction xs with
 | nil => exact Run.stop (by simp)
 | cons b xs ih =>
   have p := Run.pop (k := k) (s := Function.update s k (b::xs))
   simp only [Function.update_self,List.tail_cons,Function.update_idem] at p
   have r := Run.more (k := k) (f := Option.isSome) (by simp) p ih
   convert r using 1 <;> first | omega | rfl | (simp; omega)

def wipe (idle : K) : List K → Cmd K
 | [] => clear idle
 | i :: is => .seq (clear i) (wipe idle is)
noncomputable def wipeRun (idle : K) (ks : List K) (s : Store K) (B : Nat) (bound : ∀ i, (s i).length ≤ B) :
 Σ n, Run (wipe idle ks) s (fun i => if i ∈ idle::ks then [] else s i) n ×' (n ≤ (ks.length+1)*(2*B+1)) := by
 induction ks generalizing s with
 | nil =>
   have r := clearRun idle s (s idle)
   rw [Function.update_eq_self] at r
   exact ⟨2*(s idle).length+1,by change Run (clear idle) _ _ _; convert r using 1; funext j; by_cases h : j = idle <;> simp [Function.update,h],by simpa using Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound idle)) 1⟩
 | cons k ks ih =>
   have r := clearRun k s (s k); rw [Function.update_eq_self] at r
   obtain ⟨n,t,h⟩ := ih (Function.update s k []) (fun i => by by_cases H : i = k <;> simp_all [Function.update])
   refine ⟨n+(2*(s k).length+1),?_,?_⟩
   · change Run (.seq _ _) _ _ _; convert Run.seq r t using 1
     funext j; by_cases A : j = idle <;> by_cases B : j = k <;> by_cases C : j ∈ ks <;> simp_all [Function.update]
   · change _ ≤ ((ks.length+1)+1)*(2*B+1); rw [Nat.succ_mul (ks.length+1) (2*B+1)]; exact Nat.add_le_add h (by have := bound k; omega)
noncomputable def others [Fintype K] (a : K) : List K := (Finset.univ.erase a).toList
@[simp] theorem mem_others [Fintype K] {i a : K} : i ∈ others a ↔ i ≠ a := by simp [others]
noncomputable def finish [Fintype K] (p : Cmd K) (a o : K) : Cmd K := .seq p (.seq (wipe o (others a)) (Emit.reverseOnto a o))
noncomputable def finishRun [Fintype K] {p : Cmd K} {i a o : K} (ha : a ≠ o) {x y : List Bool} {s : Store K} {n : Nat}
 (r : Run p (singleStack i x) s n) (out : s a = y.reverse) :
 Σ m, Run (finish p a o) (singleStack i x) (singleStack o y) m ×' (m ≤ n+((others a).length+1)*(2*(x.length+n)+1)+(4*(x.length+n)+1)) := by
 have bound j : (s j).length ≤ x.length+n := (growth r j).trans (by by_cases h : j = i <;> simp [singleStack,h])
 obtain ⟨b,w,hb⟩ := wipeRun o (others a) s _ bound
 let nils : Store K := fun _ => []
 have rev := Emit.reverseRun ha nils y.reverse []
 have start : (fun j => if j ∈ o :: others a then [] else s j) = Function.update (Function.update nils o []) a y.reverse := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [Function.update,nils]
 have done : Function.update (Function.update nils o y) a [] = singleStack o y := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [singleStack,Function.update,nils]
 rw [start] at w
 simp only [List.reverse_reverse,List.append_nil,done,List.length_reverse] at rev
 have hlen := bound a; rw [out,List.length_reverse] at hlen
 exact ⟨_,Run.seq r (Run.seq w rev),by omega⟩
end Compact.Cleanup
end

-- Prim
section
namespace Compact.Prim
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {J : Type} [DecidableEq J]
private abbrev U (s : Store J) (k : J) (v : List Bool) := Function.update s k v
def clear (d : J) : Cmd J := .loop d Option.isSome (.pop d)
noncomputable def clearRun (d : J) (s : Store J) : Run (clear d) s (U s d []) (2*(s d).length+1) := by
 suffices H : ∀ xs : List Bool, Run (clear d) (U s d xs) (U s d []) (2*xs.length+1) by simpa using H (s d)
 intro xs; induction xs with
 | nil => exact Run.stop (by simp [U])
 | cons b xs ih =>
   have p := Run.pop (s := U s d (b::xs)) (k := d)
   simp [U] at p
   have r := Run.more (k:=d) (f:=Option.isSome) (by simp) p ih
   convert r using 1 <;> rfl

def splitBit (f : Bool → Bool) (w i d : J) : Cmd J := .test w (· == some true)
 (.seq (.push i true) (.seq (.push d (f true)) (.pop w)))
 (.seq (.push i false) (.seq (.push d (f false)) (.pop w)))
def splitBack (f : Bool → Bool) (w i d : J) : Cmd J := .loop w Option.isSome (splitBit f w i d)
private abbrev A (s : Store J) (w i d : J) (xs ys zs : List Bool) := U (U (U s d zs) i ys) w xs
private noncomputable def splitRun (f : Bool → Bool) {w i d : J} (wi : w ≠ i) (wd : w ≠ d) (id' : i ≠ d) (s : Store J) (xs ys zs : List Bool) :
 Run (splitBack f w i d) (A s w i d xs ys zs) (A s w i d [] (xs.reverse ++ ys) (xs.reverse.map f ++ zs)) (5*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [A,U])
 | cons b xs ih =>
   let t := A s w i d (b::xs) ys zs
   have p := Run.seq (Run.push (s:=t) (k:=i) (b:=b)) (Run.seq (Run.push (k:=d) (b:=f b)) (Run.pop (k:=w)))
   have E : Function.update (Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w (((Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w).tail) = A s w i d xs (b::ys) (f b::zs) := by
     dsimp [t,A,U]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   rw [E] at p
   have q : Run (splitBit f w i d) t (A s w i d xs (b::ys) (f b::zs)) 4 := by
     cases b
     · exact Run.no (by simp [t,A,U]) p
     · exact Run.yes (by simp [t,A,U]) p
   have r := Run.more (k:=w) (f:=Option.isSome) (by simp [t,A,U]) q (ih (b::ys) (f b::zs))
   convert r using 1 <;> first | rfl | simp [List.reverse_cons,List.append_assoc]

def clone (f : Bool → Bool) (d i w : J) : Cmd J := .seq (clear d) (.seq (Emit.reverseOnto i w) (splitBack f w i d))
noncomputable def cloneRun (f : Bool → Bool) {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (clone f d i w) s (U s d ((s i).map f)) (2*(s d).length+9*(s i).length+3) := by
 have a := clearRun d s
 have b := Emit.reverseRun iw (U s d []) (s i) []
 have c := splitRun f iw.symm dw.symm di.symm s (s i).reverse [] []
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b c
 convert Run.seq a (Run.seq (p:=Emit.reverseOnto i w) (q:=splitBack f w i d) (s:=U s d []) (t:=A s w i d (s i).reverse [] []) (by convert b using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))) c) using 1
 · rfl
 · (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

def len (d i w : J) := clone (fun _ => true) d i w
abbrev copyLen (d src w : J) := len d src w
noncomputable def lenRun {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (len d i w) s (U s d (List.replicate (s i).length true)) (2*(s d).length+9*(s i).length+3) := by
 simpa [len,List.map_const'] using cloneRun (fun _ => true) di dw iw s empty

def emit (r out w : J) : Cmd J := .seq (Emit.reverseOnto r w) (.seq (splitBack (fun _ => true) w r out) (.push out false))
noncomputable def emitRun {r out w : J} (ro : r ≠ out) (rw' : r ≠ w) (ow : out ≠ w) (s : Store J) (empty : s w = []) :
 Run (emit r out w) s (U s out ((encodeWord (s r).length).reverse ++ s out)) (9*(s r).length+3) := by
 have a := Emit.reverseRun rw' s (s r) []
 have b := splitRun (fun _ => true) rw'.symm ow.symm ro s (s r).reverse [] (s out)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.map_const'] at a b
 let t := A s w r out [] (s r) (List.replicate (s r).length true ++ s out)
 have p := Run.push (s:=t) (k:=out) (b:=false)
 have a' : Run (Emit.reverseOnto r w) s (A s w r out (s r).reverse [] (s out)) (4*(s r).length+1) := by convert a using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 convert Run.seq a' (Run.seq b p) using 1
 · rfl
 · simp only [encodeWord,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]; dsimp [t,A]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

private def skipN (n x : J) : Cmd J := .loop n Option.isSome (.seq (.pop n) (.pop x))
private noncomputable def skipRun {n x : J} (nx : n ≠ x) (s : Store J) (ns xs : List Bool) :
 Run (skipN n x) (U (U s x xs) n ns) (U (U s x (xs.drop ns.length)) n []) (3*ns.length+1) := by
 induction ns generalizing xs with
 | nil => simpa [skipN] using (Run.stop (p:=Cmd.seq (.pop n) (.pop x)) (k:=n) (f:=Option.isSome) (s:=U (U s x xs) n []) (by simp [U]))
 | cons b ns ih =>
   let t := U (U s x xs) n (b::ns)
   have a := Run.seq (Run.pop (s:=t) (k:=n)) (Run.pop (k:=x))
   have a' : Run (.seq (.pop n) (.pop x)) t (U (U s x xs.tail) n ns) 2 := by convert a using 1; dsimp [t]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   have r := Run.more (k:=n) (f:=Option.isSome) (by simp [t,U]) a' (ih xs.tail)
   convert r using 1
   · rfl
   · cases xs <;> simp [List.drop_succ_cons]
   · simp; omega

def read (d idx input : J) (w : Fin 3 → J) : Cmd J :=
 .seq (len (w 0) idx (w 2)) (.seq (clone id (w 1) input (w 2)) (.seq (skipN (w 0) (w 1)) (.seq (clear d) (.seq (.test (w 1) (· == some true) (.push d true) (.pop d)) (clear (w 1))))))

private noncomputable def bitRun (x d : J) (s : Store J) (e : s d = []) :
 Run (.test x (· == some true) (.push d true) (.pop d)) s (U s d (List.replicate (if (s x).head?.getD false then 1 else 0) true)) 2 := by
 cases h : (s x).head? with
 | none => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
 | some b => cases b with
   | false => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
   | true => exact Run.yes (by simp [h]) (by simpa [h,e,U] using (Run.push (k:=d) (b:=true) (s:=s)))

noncomputable def readRun {d idx input : J} {w : Fin 3 → J} (inj : Function.Injective w)
 (hd : ∀ j, w j ≠ d) (hi : ∀ j, w j ≠ idx) (hx : ∀ j, w j ≠ input) (s : Store J) (empty : ∀ j, s (w j) = []) :
 Run (read d idx input w) s (U s d (List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true))
 (12*(s idx).length+9*(s input).length+2*(s d).length+2*((s input).length-(s idx).length)+11) := by
 have hn : w 0 ≠ w 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (inj h)
 have hn2 : w 0 ≠ w 2 := fun h => (by decide : (0:Fin 3) ≠ 2) (inj h)
 have hx2 : w 1 ≠ w 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (inj h)
 let ns := List.replicate (s idx).length true
 let xs := s input
 let ys := xs.drop ns.length
 let result := List.replicate (if ys.head?.getD false then 1 else 0) true
 let t := U s (w 0) ns
 let u := U s (w 1) ys
 let v := U u d []
 have a := lenRun (hi 0) hn2 (hi 2).symm s (empty 2)
 have b := cloneRun id (hx 1) hx2 (hx 2).symm t (by simp [t,U,hn2.symm,empty])
 simp only [List.map_id] at b
 have c := skipRun hn s ns xs
 have c' : Run (skipN (w 0) (w 1)) (U t (w 1) (t input)) u (3*ns.length+1) := by
   convert c using 1
   · dsimp [xs,t]; have := hx 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   · dsimp [ys,u]; have := empty 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 have f := clearRun d u
 have g := bitRun (w 1) d v (by simp [v,U])
 have gv : v (w 1) = ys := by simp [v,u,U,hd 1]
 rw [gv] at g
 have z := clearRun (w 1) (U v d result)
 have allr := Run.seq a (Run.seq b (Run.seq c' (Run.seq f (Run.seq g z))))
 have res : result = List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true := by simp [result,ys,xs,ns]
 have finalE : U (U v d result) (w 1) [] = U s d result := by dsimp only [v,u]; have := hd 1; have := empty 1; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 change Run _ _ (U (U v d result) (w 1) []) _ at allr
 rw [finalE,res] at allr
 convert allr using 1
 · rfl
 · simp [t,u,v,U,hn.symm,(hd 1).symm,hd 1,(hx 0).symm,empty,ys,xs,ns]; omega

noncomputable def copyLenRun {d src w : J} (ds : d ≠ src) (dw : d ≠ w) (sw : src ≠ w) (s : Store J) (empty : s w = []) :
 Run (copyLen d src w) s (U s d (List.replicate (s src).length true)) (2*(s d).length+9*(s src).length+3) := lenRun ds dw sw s empty

theorem readCost_le (d i x : Nat) : 12*i+9*x+2*d+2*(x-i)+11 ≤ 12*(1+d+i+x) := by omega

end Compact.Prim
end

-- Physical
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
abbrev J (K : Type) (N : Nat) := K ⊕ Fin N ⊕ (Fin 3 ⊕ Fin 3)
abbrev reg (k : K) : J K N := .inl k
abbrev slot (i : Fin N) : J K N := .inr (.inl i)
abbrev io (i : Fin 3) : J K N := .inr (.inr (.inl i))
abbrev tmp (i : Fin 3) : J K N := .inr (.inr (.inr i))
def repr (x : List Bool) (f : Bank N) (s : S K) : Store (J K N)
 | .inl k => List.replicate (s.reg k) true
 | .inr (.inl i) => List.replicate (f i) true
 | .inr (.inr (.inl i)) => if i = 0 then x else if i = 1 then (encodeWords s.words).reverse else []
 | .inr (.inr (.inr _)) => []
@[simp] theorem setSlot (x f s) (i : Fin N) (n : Nat) : Function.update (repr (K:=K) x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s := by
 funext j; rcases j with k|(l|(u|v)); swap; by_cases h : l=i <;> simp [Function.update,repr,h]; all_goals rfl
@[simp] theorem setReg (x) (f : Bank N) (s : S K) (k : K) (n c : Nat) : Function.update (repr x f s) (reg k) (List.replicate n true) = repr x f (s.put k n c) := by
 funext j; rcases j with k'|(l|z)
 · by_cases h : k'=k <;> simp [repr,S.put,Function.update,h]
 · rfl
 · cases z <;> rfl
theorem wordsAppend (ws : List Nat) (n : Nat) : encodeWords (ws++[n]) = encodeWords ws ++ encodeWord n := by
 induction ws <;> simp_all [encodeWords,List.append_assoc]
@[simp] theorem setOut (x f) (s : S K) (n c : Nat) : Function.update (repr (N:=N) x f s) (io 1) ((encodeWord n).reverse ++ (encodeWords s.words).reverse) = repr x f ⟨s.reg,s.words++[n],c⟩ := by
 funext j; rcases j with k|(l|(u|v))
 · rfl
 · rfl
 · fin_cases u <;> simp [Function.update,repr,wordsAppend,List.reverse_append]
 · rfl
noncomputable def layout (K : Type) [DecidableEq K] (N : Nat) : Layout K (J K N) N where
 C := 20
 scale := by decide
 reg := reg
 slot := slot
 repr := repr
 headR := by intros; rfl
 headL := by intros; rfl
 updateL := setSlot
 tick := by intros; rfl
 snapshot i k := Prim.len (slot i) (reg k) (tmp 0)
 snapRun x f s i k hi := by
   have r := Prim.lenRun (d:=slot i) (i:=reg k) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [show (repr x f s (reg k)).length = s.reg k by simp [repr],show (repr x f s (slot i)).length = 0 by simp [repr,hi],setSlot] at r
   exact ⟨_,r,by omega⟩
end Compact.Reg.Phys
end

-- Base
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
private theorem rlen (x) (f : Bank N) (s : S K) (k : K) : (repr x f s (reg k)).length = s.reg k := List.length_replicate
private theorem ri (x) (f : Bank N) (s : S K) : repr x f s (io 0) = x := rfl
private theorem ro (x) (f : Bank N) (s : S K) : repr x f s (io 1) = (encodeWords s.words).reverse := rfl
noncomputable def base (K : Type) [DecidableEq K] (N : Nat) : Base (layout K N) where
 zero d k := ⟨Prim.clear (reg k),fun x f s _ => by
   have r := Prim.clearRun (reg k) (repr x f s)
   have e := setReg x f s k (0) (1+s.reg k)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   simp only [List.replicate_zero] at e
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 inc d k := ⟨.push (reg k) true,fun x f s _ => by
   have r := Run.push (s:=repr x f s) (k:=reg k) (b:=true)
   have e := setReg x f s k (s.reg k+1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [List.replicate_succ] at e
   change Run _ _ (Function.update _ _ (true :: List.replicate (s.reg k) true)) _ at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 dec d k := ⟨.pop (reg k),fun x f s _ => by
   have r := Run.pop (s:=repr x f s) (k:=reg k)
   have e := setReg x f s k (s.reg k-1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   have drop : (repr x f s (reg k)).tail = List.replicate (s.reg k-1) true := by simp [repr,List.tail_replicate]
   rw [drop] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 len d k := ⟨Prim.len (reg k) (io 0) (tmp 0),fun x f s _ => by
   have r := Prim.lenRun (d:=reg k) (i:=io 0) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   have e := setReg x f s k (x.length) (1+s.reg k+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 read d k j := ⟨Prim.read (reg k) (reg j) (io 0) tmp,fun x f s _ => by
   have r := Prim.readRun (d:=reg k) (idx:=reg j) (input:=io 0) (w:=tmp) (by intro a b h; simpa using h) (by simp) (by simp) (by simp) (repr x f s) (fun _ => rfl)
   have e := setReg x f s k (if x[s.reg j]?.getD false then 1 else 0) (1+s.reg k+s.reg j+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 emit d k := ⟨Prim.emit (reg k) (io 1) (tmp 0), fun x f s _ => by
   have r := Prim.emitRun (r:=reg k) (out:=io 1) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ro] at r
   rw [setOut x f s (s.reg k) (s.work+(1+s.reg k))] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
end Compact.Reg.Phys
end

-- Realize
section
namespace Compact.Reg
open Cmd Phys Polynomial Turing OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] [Fintype K]
noncomputable def realize (p : P K) (F : List Bool → A) (enc : A → List Bool) (T : Polynomial Nat)
 (words : ∀ x, encodeWords (p.exec x S.init).words = enc (F x))
 (cost : ∀ x, (p.exec x S.init).work ≤ T.eval x.length) : TM2ComputableInPolyTime id enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o id enc F u
 intro x
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F x)).reverse := by change (encodeWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   simp [z]; have := cost x; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X,id_eq]
 gcongr
end Compact.Reg
end

-- FiniteRegs
section
/- A fixed register term mentions only finitely many locations. -/
namespace Compact.Reg
namespace P
def top : P Nat → Nat
 | .zero r | .inc r | .dec r | .len r | .emit r => r
 | .read d i => max d i | .seq a b => max a.top b.top
 | .branch r a b => max r (max a.top b.top) | .repeatN r b => max r b.top

def trim (n : Nat) (p : P Nat) (h : p.top < n) : P (Fin n) := match p with
 | .zero r => .zero ⟨r,h⟩ | .inc r => .inc ⟨r,h⟩ | .dec r => .dec ⟨r,h⟩ | .len r => .len ⟨r,h⟩ | .emit r => .emit ⟨r,h⟩
 | .read d i => .read ⟨d,lt_of_le_of_lt (le_max_left ..) h⟩ ⟨i,lt_of_le_of_lt (le_max_right ..) h⟩
 | .seq a b => .seq (trim n a (lt_of_le_of_lt (le_max_left ..) h)) (trim n b (lt_of_le_of_lt (le_max_right ..) h))
 | .branch r a b => .branch ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n a (lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) h)) (trim n b (lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) h))
 | .repeatN r b => .repeatN ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n b (lt_of_le_of_lt (le_max_right ..) h))

def restrict (n : Nat) (s : S Nat) : S (Fin n) := ⟨fun j => s.reg j.val,s.words,s.work⟩
private theorem restrict_put {n} (s : S Nat) (r : Fin n) (v c) : (restrict n s).put r v c = restrict n (s.put r.val v c) := by
 unfold S.put restrict; congr 1; funext j; by_cases e : j = r
 · subst j; simp
 · simp [Function.update_of_ne e,Function.update_of_ne (show j.val ≠ r.val from fun h => e (Fin.ext h))]
private theorem restrict_tick (n s c) : (restrict n s).tick c = restrict n (s.tick c) := rfl

theorem trim_exec (p : P Nat) (x n h) (s : S Nat) : (trim n p h).exec x (restrict n s) = restrict n (p.exec x s) := by
 induction p generalizing s with
 | zero | inc | dec | len | read => apply restrict_put
 | emit => rfl
 | seq a b ia ib => simp only [trim,P.exec,ia,ib]
 | branch r a b ia ib => simp only [trim,P.exec,restrict_tick]; change (if s.reg r ≠ 0 then _ else _) = _; split <;> rename_i hh <;> simp_all
 | repeatN r b ib =>
   have aux (k : Nat) (t : S Nat) (hb : b.top < n) : (fun z => ((trim n b hb).exec x z).tick 1)^[k] (restrict n t) = restrict n ((fun z => (b.exec x z).tick 1)^[k] t) := by
     induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,ib,restrict_tick]
   simp only [trim,P.exec,restrict_tick]; apply aux
abbrev finite (p : P Nat) : P (Fin (p.top+1)) := trim _ p (Nat.lt_succ_self _)
theorem finite_exec (p : P Nat) (x) : p.finite.exec x S.init = restrict _ (p.exec x S.init) := trim_exec p x (p.top+1) (Nat.lt_succ_self _) S.init
end P
end Compact.Reg
end

-- WS
section
/- Word streams compiled to the Compact.Reg register machine.
Register macros adapted from the t_7d9f7135 release (OpenAI/openai math,
3344da59991ed94f9ba711217b29c1d760badfa6; see LICENSE.openai). -/
namespace Compact.WS
open Compact.Reg

theorem iterInc (x : List Bool) (r : Nat) (s : S Nat) (n : Nat) : (fun t => ((P.inc r).exec x t).tick 1)^[n] s = ⟨Function.update s.reg r (s.reg r+n),s.words,s.work+2*n⟩ := by
 induction n with
 | zero => simp [Function.update_eq_self]
 | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.mul_succ,Nat.add_assoc]

def acc (d r : Nat) : P Nat := .repeatN r (.inc d)
theorem acc_exec (d r : Nat) (x) (s : S Nat) : (acc d r).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 unfold acc; rw [P.exec,iterInc]; simp only [S.tick]; congr 1; omega

def copy (d r : Nat) : P Nat := .seq (.zero d) (acc d r)
theorem copy_exec (x) (s : S Nat) {d r} (h : r ≠ d) : (copy d r).exec x s = ⟨Function.update s.reg d (s.reg r),s.words,s.work+2+s.reg d+3*s.reg r⟩ := by
 simp [copy,P.exec,S.put,acc_exec,Function.update_of_ne h,Function.update_idem]; omega

def minus (d r : Nat) : P Nat := .repeatN r (.dec d)
theorem minus_exec (x) (s : S Nat) (d r : Nat) : (minus d r).exec x s = ⟨Function.update s.reg d (s.reg d - s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((P.dec d).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d-n),t.words,t.work+2*n⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.sub_sub,Nat.mul_succ,Nat.add_assoc]
 unfold minus; rw [P.exec,aux]; simp only [S.tick]; congr 1; omega

def madd (d a b : Nat) : P Nat := .repeatN a (acc d b)
theorem madd_exec (x) (s : S Nat) (d a b : Nat) (hb : b ≠ d) : (madd d a b).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg a*s.reg b),s.words,s.work+1+s.reg a+s.reg a*(2+3*s.reg b)⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((acc d b).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d+n*t.reg b),t.words,t.work+n*(2+3*t.reg b)⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih,acc_exec]; simp [Function.update_of_ne hb,S.tick,Function.update_idem,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega
 unfold madd; rw [P.exec,aux]; simp [S.tick,Nat.add_assoc]

def bump (d : Nat) : Nat → P Nat
 | 0 => .zero d | n+1 => .seq (bump d n) (.inc d)
theorem bump_exec (x) (s : S Nat) (d n) : (bump d n).exec x s = ⟨Function.update s.reg d n,s.words,s.work+1+s.reg d+n⟩ := by
 induction n with
 | zero => simp [bump,P.exec,S.put,Nat.add_assoc]
 | succ n ih => simp [bump,P.exec,S.put,ih,Function.update_idem,Nat.add_assoc]

/-- A bounded loop, stated as an invariant over the actual iterates. -/
theorem loop (x : List Bool) (r : Nat) (b : P Nat) (s : S Nat) (I : Nat → S Nat → Prop)
 (h0 : I 0 (s.tick (1+s.reg r))) (hs : ∀ k z, k < s.reg r → I k z → I (k+1) ((b.exec x z).tick 1)) :
 I (s.reg r) ((P.repeatN r b).exec x s) := by
 have h : ∀ k ≤ s.reg r, I k ((fun t => (b.exec x t).tick 1)^[k] (s.tick (1+s.reg r))) := by
   intro k hk
   induction k with
   | zero => exact h0
   | succ k ih => rw [Function.iterate_succ_apply']; exact hs k _ (by omega) (ih (by omega))
 exact h _ le_rfl

inductive Op | add | sub | mul
def Op.eval : Op → Nat → Nat → Nat | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul
def Op.combine (op : Op) (d : Nat) : P Nat := match op with
 | .add => .seq (copy d (d+1)) (acc d (d+2))
 | .sub => .seq (copy d (d+1)) (minus d (d+2))
 | .mul => .seq (.zero d) (madd d (d+1) (d+2))
theorem combine_spec (op : Op) (d x) (s : S Nat) : let t := (op.combine d).exec x s
 t.reg = Function.update s.reg d (op.eval (s.reg (d+1)) (s.reg (d+2))) ∧ t.words = s.words := by
 cases op <;> simp [Op.combine,Op.eval,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,Function.update_of_ne (show d+2 ≠ d by omega),Function.update_idem,S.put]

/-- Bounded arithmetic over the input bits; `sum n b` binds a new loop index. -/
inductive E : Type → Type 1 where
 | var (a : α) : E α
 | const (n : Nat) : E α
 | len : E α
 | read (i : E α) : E α
 | bin (op : Op) (a b : E α) : E α
 | cond (c y n : E α) : E α
 | sum (n : E α) (b : E (Option α)) : E α

namespace E
def val (x : List Bool) : (α → Nat) → E α → Nat
 | v, .var a => v a
 | _, .const n => n
 | _, .len => x.length
 | v, .read i => if x[val x v i]?.getD false then 1 else 0
 | v, .bin op a b => op.eval (val x v a) (val x v b)
 | v, .cond c a b => if val x v c ≠ 0 then val x v a else val x v b
 | v, .sum n b => ∑ j ∈ Finset.range (val x v n), val x (fun o => o.elim j v) b

def code : (α → Nat) → Nat → E α → P Nat
 | ref, d, .var a => copy d (ref a)
 | _, d, .const n => bump d n
 | _, d, .len => .len d
 | ref, d, .read i => .seq (code ref d i) (.read d d)
 | ref, d, .bin op a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (op.combine d))
 | ref, d, .cond c y n => .seq (code ref d c) (.branch d (code ref d y) (code ref d n))
 | ref, d, .sum n b => .seq (code ref (d+1) n) (.seq (.zero d) (.seq (.zero (d+2))
     (.repeatN (d+1) (.seq (code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))))))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (e : E α) (s t : S Nat) :=
 t.reg d = e.val x (s.reg ∘ ref) ∧ (∀ j < d, t.reg j = s.reg j) ∧ t.words = s.words

theorem envEq {ref : α → Nat} {s t : S Nat} {d : Nat} (hr : ∀ a, ref a < d) (hf : ∀ j < d, t.reg j = s.reg j) : t.reg ∘ ref = s.reg ∘ ref := funext fun a => hf _ (hr a)

theorem code_spec (e : E α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d e s ((code ref d e).exec x s) := by
 induction e generalizing d s with
 | var a => simp [At,code,copy_exec x s (Nat.ne_of_lt (hr a)),val,Function.comp_def]; intro j h; exact Function.update_of_ne (by omega) ..
 | const n => simp [At,code,bump_exec,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | len => simp [At,code,P.exec,S.put,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | read i ih =>
   obtain ⟨he,hf,hw⟩ := ih ref d hr s; simp [At,code,P.exec,S.put,val,he,hw]; intro j h; rw [Function.update_of_ne (by omega : j ≠ d),hf _ h]
 | bin op a b ia ib =>
   let t := (code ref (d+1) a).exec x s
   let u := (code ref (d+2) b).exec x t
   have ha := ia ref (d+1) (fun j => by have := hr j; omega) s
   have hb := ib ref (d+2) (fun j => by have := hr j; omega) t
   obtain ⟨h,w⟩ := combine_spec op d x u
   change At x ref d _ s ((op.combine d).exec x u)
   refine ⟨?_,?_,?_⟩
   · rw [h,Function.update_self,hb.2.1 (d+1) (by omega),ha.1,hb.1,envEq (d:=d+1) (fun j => by have := hr j; omega) ha.2.1]; rfl
   · intro j hj; rw [h,Function.update_of_ne (by omega : j ≠ d),hb.2.1 _ (by omega),ha.2.1 _ (by omega)]
   · rw [w,hb.2.2,ha.2.2]
 | cond c y n ic iy ineg =>
   let t := (code ref d c).exec x s
   obtain ⟨he,hf,hw⟩ : At x ref d c s t := ic ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   split <;> rename_i h
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hy.1 (And.intro (fun j hj => (hy.2.1 j hj).trans (hf j hj)) (hy.2.2.trans hw)))
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hn.1 (And.intro (fun j hj => (hn.2.1 j hj).trans (hf j hj)) (hn.2.2.trans hw)))
 | sum n b ihn ihb =>
   let t := (code ref (d+1) n).exec x s
   have hn : At x ref (d+1) n s t := ihn ref (d+1) (fun j => by have := hr j; omega) s
   let u := ((P.zero (d+2)).exec x ((P.zero d).exec x t))
   let ρ := fun o : Option _ => o.elim (d+2) ref
   have hρ (o) : ρ o < d+3 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.val x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.reg d = ∑ j ∈ Finset.range k, f j ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ z.words = s.words
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by
     simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hn.2.1 j (by omega)]
   have cnt : u.reg (d+1) = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x (d+1) (.seq (code ρ (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u I (by
       refine ⟨by simp [u,P.exec,S.put,S.tick],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj,by simp [u,P.exec,S.put,S.tick,hn.2.2]⟩)
     (by
       intro k z _ ⟨hz0,hz2,hzf,hzw⟩
       let v := (code ρ (d+3) b).exec x z
       have hb := ihb ρ (d+3) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz2
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,acc_exec,S.put,S.tick]
       refine ⟨?_,?_,?_,?_⟩
       · simp [Function.update_of_ne (by omega : d ≠ d+2),hb.2.1 d (by omega),hz0,hb.1,Finset.sum_range_succ,f,v]
       · simp [hb.2.1 (d+2) (by omega),hz2,Function.update_of_ne (by omega : d+2 ≠ d)]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hb.2.1 j (by omega),hzf j hj]
       · simp [hb.2.2,hzw])
   rw [cnt] at main
   exact ⟨main.1,main.2.2.1,main.2.2.2⟩
end E

/-- Streams of words: ranges bind a new index, guards test nonzero values. -/
inductive W : Type → Type 1 where
 | nil : W α
 | word (e : E α) : W α
 | cat (a b : W α) : W α
 | range (n : E α) (b : W (Option α)) : W α
 | guard (c : E α) (y n : W α) : W α

namespace W
def eval (x : List Bool) : (α → Nat) → W α → List Nat
 | _, .nil => []
 | v, .word e => [e.val x v]
 | v, .cat a b => eval x v a ++ eval x v b
 | v, .range n b => (List.range (n.val x v)).flatMap fun j => eval x (fun o => o.elim j v) b
 | v, .guard c y n => if c.val x v ≠ 0 then eval x v y else eval x v n

def code : (α → Nat) → Nat → W α → P Nat
 | _, d, .nil => .zero d
 | ref, d, .word e => .seq (e.code ref d) (.emit d)
 | ref, d, .cat a b => .seq (code ref d a) (code ref d b)
 | ref, d, .range n b => .seq (n.code ref d) (.seq (.zero (d+1)) (.repeatN d (.seq (code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))))
 | ref, d, .guard c y n => .seq (c.code ref d) (.branch d (code ref d y) (code ref d n))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (w : W α) (s t : S Nat) :=
 t.words = s.words ++ w.eval x (s.reg ∘ ref) ∧ ∀ j < d, t.reg j = s.reg j

theorem code_spec (w : W α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d w s ((code ref d w).exec x s) := by
 induction w generalizing d s with
 | nil => simp [At,code,eval,P.exec,S.put]; intro j h; exact Function.update_of_ne (by omega) ..
 | word e =>
   have h := E.code_spec e x ref d hr s
   simp [At,code,eval,P.exec,h.2.2,h.1]; exact h.2.1
 | cat a b ia ib =>
   have ha := ia ref d hr s; have hb := ib ref d hr ((code ref d a).exec x s)
   unfold At at ha hb
   rw [E.envEq hr ha.2] at hb
   exact ⟨by simp [code,P.exec,eval,hb.1,ha.1],fun j hj => (hb.2 j hj).trans (ha.2 j hj)⟩
 | guard c y n iy ineg =>
   let t := (c.code ref d).exec x s
   obtain ⟨he,hf,hw⟩ := E.code_spec c x ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   have ev : (t.tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr hf
   unfold At at hy hn
   rw [ev] at hy hn
   split <;> rename_i h <;> rw [he] at h
   · exact ⟨by rw [hy.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hy.2 j hj).trans (hf j hj)⟩
   · exact ⟨by rw [hn.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hn.2 j hj).trans (hf j hj)⟩
 | range n b ib =>
   let t := (n.code ref d).exec x s
   have hn : E.At x ref d n s t := E.code_spec n x ref d hr s
   let u := (P.zero (d+1)).exec x t
   let ρ := fun o : Option _ => o.elim (d+1) ref
   have hρ (o) : ρ o < d+2 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.eval x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.words = s.words ++ (List.range k).flatMap f ∧ z.reg (d+1) = k ∧ ∀ j < d, z.reg j = s.reg j
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+1),hn.2.1 j hj]
   have cnt : u.reg d = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x d (.seq (code ρ (d+2) b) (.inc (d+1))) u I
     ⟨by simp [u,P.exec,S.put,S.tick,hn.2.2],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj⟩
     (by
       intro k z _ ⟨hzw,hz1,hzf⟩
       have hb := ib ρ (d+2) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz1
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,S.put,S.tick]
       refine ⟨?_,?_,?_⟩
       · simp [hb.1,hzw,List.range_succ,f]
       · simp [hb.2 (d+1) (by omega),hz1]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+1),hb.2 j (by omega),hzf j hj])
   rw [cnt] at main
   exact ⟨main.1,main.2.2⟩
end W
end Compact.WS
end

-- WSBound
section
/- Polynomial work bounds for word-stream programs. -/
namespace Compact.WS
open Compact.Reg Polynomial
abbrev Poly := Polynomial Nat
theorem mono (p : Poly) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
 induction p using Polynomial.induction_on' with
 | add _ _ ha hb => simpa using Nat.add_le_add ha hb
 | monomial n c => simp only [Polynomial.eval_monomial]; gcongr

/-- Two tiers: environment values stay below `a`, scratch below `m`. Values
written are bounded by `p a`; work grows by at most `p (a+m)`. -/
def ELim (e : E α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 e.val x (s.reg ∘ ref) ≤ p.eval a ∧ (∀ j, ((e.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧
 ((e.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

def WLim (w : W α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 (∀ j, ((w.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧ ((w.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

theorem combine_work (op : Op) (d x) (u : S Nat) : ((op.combine d).exec x u).work ≤ u.work + 3 + u.reg d + 3*u.reg (d+1) + 3*u.reg (d+2) + 3*(u.reg (d+1)*u.reg (d+2)) := by
 cases op <;> simp [Op.combine,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,S.put,Function.update_of_ne (show d+1 ≠ d by omega),Function.update_of_ne (show d+2 ≠ d by omega)] <;> nlinarith

theorem upd_le {f : Nat → Nat} {M v : Nat} (h : ∀ j, f j ≤ M) (hv : v ≤ M) (d j : Nat) : Function.update f d v j ≤ M := by
 by_cases e : j = d
 · subst e; simpa using hv
 · rw [Function.update_of_ne e]; exact h j

theorem op_le (op : Op) {u v U V : Nat} (hu : u ≤ U) (hv : v ≤ V) : op.eval u v ≤ U + V + U*V := by
 have := Nat.mul_le_mul hu hv
 cases op <;> simp only [Op.eval,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] <;> omega

theorem sum_step (x) (v : S Nat) (d : Nat) :
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg d = v.reg d + v.reg (d+3) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg (d+2) = v.reg (d+2) + 1 ∧
  (∀ j, j ≠ d → j ≠ d+2 → (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg j = v.reg j) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).work = v.work + 3 + 3*v.reg (d+3) := by
 simp only [P.exec, acc_exec, S.put, S.tick]
 refine ⟨?_,?_,fun j h1 h2 => ?_,?_⟩
 · rw [Function.update_of_ne (by omega : d ≠ d+2), Function.update_self]
 · rw [Function.update_self, Function.update_of_ne (by omega : d+2 ≠ d)]
 · rw [Function.update_of_ne h2, Function.update_of_ne h1]
 · omega

theorem zero2 (x) (t : S Nat) (d : Nat) :
  (∀ j, ((P.zero (d+2)).exec x ((P.zero d).exec x t)).reg j = if j = d ∨ j = d+2 then 0 else t.reg j) ∧
  ((P.zero (d+2)).exec x ((P.zero d).exec x t)).work = t.work + 2 + t.reg d + t.reg (d+2) := by
 simp only [P.exec, S.put]
 refine ⟨fun j => ?_,?_⟩
 · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
 · rw [Function.update_of_ne (by omega : d+2 ≠ d)]; omega

noncomputable def sumK (pn pb : Poly) : Poly := pn + pn*pb.comp (X+pn) + pb.comp (X+pn)
noncomputable def sumP (pn pb : Poly) : Poly := 3+2*X+4*pn+sumK pn pb+pn*(pb.comp (X+pn+sumK pn pb)+3*pb.comp (X+pn)+3)
noncomputable def rangeK (pn pb : Poly) : Poly := pn + pb.comp (X+pn)
noncomputable def rangeP (pn pb : Poly) : Poly := 3+2*X+4*pn+rangeK pn pb+pn*(pb.comp (X+pn+rangeK pn pb)+2)

theorem E.bound (e : E α) : ∃ p, ELim e p := by
 induction e with
 | var c =>
   refine ⟨3+3*X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,copy_exec x s (Nat.ne_of_lt (hr c)),E.val,Function.comp_apply]
   have := hv c; have := hm d; have := hm (ref c)
   simp only [eval_add,eval_mul,eval_X,eval_ofNat]
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | const n =>
   refine ⟨C (n+1)+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,bump_exec,E.val,eval_add,eval_C,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | len =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | read i ih =>
   obtain ⟨p,hp⟩ := ih
   refine ⟨1+X+3*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec i x ref d hr s
   have mp := mono p (show a ≤ a+m by omega)
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X,eval_mul,eval_ofNat] at *
   refine ⟨by split <;> omega,upd_le (fun j => (r j).trans (by omega)) (by split <;> omega) _,?_⟩
   rw [sp.1]; omega
 | bin op l r il ir =>
   obtain ⟨pl,hl'⟩ := il; obtain ⟨pr,hr'⟩ := ir
   refine ⟨3+X+4*pl+4*pr+3*(pl*pr)+pr.comp (X+pl)+pl,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   have hd2 j : ref j < d+2 := by have := hr j; omega
   obtain ⟨vl,rl,wl⟩ := hl' x ref (d+1) s a m hd1 hl hv hm
   have sl := E.code_spec l x ref (d+1) hd1 s
   unfold E.At at sl
   have hvt j : ((l.code ref (d+1)).exec x s).reg (ref j) ≤ a := by rw [sl.2.1 _ (hd1 j)]; exact hv j
   obtain ⟨vr,rr,wr⟩ := hr' x ref (d+2) _ a (max m (pl.eval a)) hd2 hl hvt rl
   have sr := E.code_spec r x ref (d+2) hd2 ((l.code ref (d+1)).exec x s)
   unfold E.At at sr
   rw [E.envEq hd1 sl.2.1] at vr sr
   have cw := combine_work op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have cs := combine_spec op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have u1 := (sr.2.1 (d+1) (by omega)).trans sl.1
   have vb := op_le op vl vr
   have e : (E.code ref d (E.bin op l r)).exec x s = (op.combine d).exec x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s)) := rfl
   have ev : (E.bin op l r).val x (s.reg ∘ ref) = op.eval (l.val x (s.reg ∘ ref)) (r.val x (s.reg ∘ ref)) := rfl
   rw [e, cs.1, ev]
   generalize (r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s) = u at *
   generalize (l.code ref (d+1)).exec x s = t at *
   rw [u1, sr.1] at cw ⊢
   have mpl := mono pl (show a ≤ a+m by omega); have mpr := mono pr (show a ≤ a+m by omega)
   have mc := mono pr (show a + max m (pl.eval a) ≤ (a+m) + pl.eval (a+m) by omega)
   have prod := Nat.mul_le_mul (vl.trans mpl) (vr.trans mpr)
   have ud := rr d
   simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
   refine ⟨by omega,upd_le (fun j => (rr j).trans (by omega)) (by omega) _,by omega⟩
 | cond c y n ic iy ineg =>
   obtain ⟨pc,hc⟩ := ic; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have env : (((c.code ref d).exec x s).tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr sc.2.1
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : E _) (pb : Poly) (hb : ELim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       b.val x (s.reg ∘ ref) ≤ (1+pc+py+pn+(py+pn).comp (X+pc)).eval a ∧
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨vb,rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     rw [env] at vb
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨by omega, fun j => (rb j).trans (by omega), by omega⟩
   have e : (E.code ref d (E.cond c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   have ev : (E.cond c y n).val x (s.reg ∘ ref) = if c.val x (s.reg ∘ ref) ≠ 0 then y.val x (s.reg ∘ ref) else n.val x (s.reg ∘ ref) := rfl
   rw [e, ev, ← sc.1]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | sum n b ihn ihb =>
   obtain ⟨pn,hn⟩ := ihn; obtain ⟨pb,hb⟩ := ihb
   refine ⟨sumP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   obtain ⟨vn,rn,wn⟩ := hn x ref (d+1) s a m hd1 hl hv hm
   have sn := E.code_spec n x ref (d+1) hd1 s
   unfold E.At at sn
   have At := E.code_spec (E.sum n b) x ref d hr s
   unfold E.At at At
   have e : (E.code ref d (E.sum n b)).exec x s = (P.repeatN (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2))))).exec x ((P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s))) := rfl
   rw [e] at At ⊢
   rw [← At.1]
   obtain ⟨ureg,uwork⟩ := zero2 x ((n.code ref (d+1)).exec x s) d
   generalize (P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s)) = u at *
   generalize (n.code ref (d+1)).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + pn.eval a * B + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 3*B + 3 := ⟨_,rfl⟩
   have cnt : u.reg (d+1) = N := by rw [ureg]; simp; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j (by omega)
   have pB : pn.eval a * B ≤ pn.eval a * B := le_rfl
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+2) ref) o < d+3 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u
     (fun k z => z.reg d ≤ k*B ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz0,hz2,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+2) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨vb,rb,wb⟩ := hb x _ (d+3) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := E.code_spec b x _ (d+3) hρ z
       unfold E.At at sb
       obtain ⟨q1,q2,q3,q4⟩ := sum_step x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z) d
       beta_reduce
       have hz' : (P.exec x (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) z).tick 1 = ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 := rfl
       rw [hz']
       generalize ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 = z' at *
       generalize (E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z = v at *
       have v3 : v.reg (d+3) ≤ B := by rw [sb.1, hB]; exact vb
       have v0 : v.reg d = z.reg d := sb.2.1 d (by omega)
       have v2 : v.reg (d+2) = z.reg (d+2) := sb.2.1 (d+2) (by omega)
       have kB : (k+1)*B ≤ pn.eval a * B := Nat.mul_le_mul_right _ (by omega)
       have kB' : (k+1)*B = k*B + B := Nat.succ_mul k B
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       have mb := mono pb (show a + pn.eval a + M ≤ a + pn.eval a + M from le_rfl)
       refine ⟨by omega,by omega,fun j hj => ?_,fun j => ?_,?_⟩
       · rw [q3 j (by omega) (by omega), sb.2.1 j (by omega)]; exact hzf j hj
       · by_cases h0 : j = d
         · subst h0; omega
         · by_cases h2 : j = d+2
           · subst h2; omega
           · rw [q3 j h0 h2]; have := rb j; omega
       · rw [q4]; have := Nat.mul_le_mul_left 3 v3; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨m0,_,_,mr,mw⟩ := main
   rw [cnt] at m0 mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have mK : pn.eval a + pn.eval a * B + B ≤ (sumK pn pb).eval (a+m) := by
     have := Nat.mul_le_mul mn mA
     simp only [sumK,eval_add,eval_mul,eval_comp,eval_X]; rw [hB]; omega
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m)) + 3*pb.eval ((a+m) + pn.eval (a+m)) + 3 by omega)
   have NB := Nat.mul_le_mul_right B vn
   have t0 := rn d; have t2 := rn (d+2)
   have kA : (sumK pn pb).eval a = pn.eval a + pn.eval a * B + B := by simp [sumK, hB]
   have mS := mono (sumK pn pb) (show a ≤ a+m by omega)
   simp only [sumP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   refine ⟨by omega,fun j => (mr j).trans (by omega),by omega⟩


theorem W.bound (w : W α) : ∃ p, WLim w p := by
 induction w with
 | nil =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [W.code,P.exec,S.put,eval_add,eval_one,eval_X]; have := hm d
   exact ⟨upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | word e =>
   obtain ⟨p,hp⟩ := E.bound e
   refine ⟨1+2*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec e x ref d hr s
   unfold E.At at sp
   have mp := mono p (show a ≤ a+m by omega)
   have e1 : (W.code ref d (W.word e)).exec x s = ⟨((e.code ref d).exec x s).reg,((e.code ref d).exec x s).words++[((e.code ref d).exec x s).reg d],((e.code ref d).exec x s).work+(1+((e.code ref d).exec x s).reg d)⟩ := rfl
   rw [e1]; simp only [eval_add,eval_one,eval_mul,eval_ofNat]
   rw [sp.1]
   exact ⟨fun j => (r j).trans (by omega),by omega⟩
 | cat a b ia ib =>
   obtain ⟨pa,ha⟩ := ia; obtain ⟨pb,hb⟩ := ib
   refine ⟨pa+pb+pb.comp (X+pa),fun x ref d s a' m hr hl hv hm => ?_⟩
   obtain ⟨r1,w1⟩ := ha x ref d s a' m hr hl hv hm
   have s1 := W.code_spec a x ref d hr s
   unfold W.At at s1
   have env j : ((W.code ref d a).exec x s).reg (ref j) ≤ a' := by rw [s1.2 _ (hr j)]; exact hv j
   obtain ⟨r2,w2⟩ := hb x ref d _ a' _ hr hl env r1
   have mpa := mono pa (show a' ≤ a'+m by omega)
   have mc := mono pb (show a' + max m (pa.eval a') ≤ (a'+m) + pa.eval (a'+m) by omega)
   have e1 : (W.code ref d (W.cat a b)).exec x s = (W.code ref d b).exec x ((W.code ref d a).exec x s) := rfl
   rw [e1]; simp only [eval_add,eval_comp,eval_X]
   exact ⟨fun j => (r2 j).trans (by omega),by omega⟩
 | guard c y n iy ineg =>
   obtain ⟨pc,hc⟩ := E.bound c; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : W _) (pb : Poly) (hb : WLim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨fun j => (rb j).trans (by omega), by omega⟩
   have e : (W.code ref d (W.guard c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   rw [e]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | range n b ib =>
   obtain ⟨pn,hn⟩ := E.bound n; obtain ⟨pb,hb⟩ := ib
   refine ⟨rangeP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vn,rn,wn⟩ := hn x ref d s a m hr hl hv hm
   have sn := E.code_spec n x ref d hr s
   unfold E.At at sn
   have e : (W.code ref d (W.range n b)).exec x s = (P.repeatN d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))).exec x ((P.zero (d+1)).exec x ((n.code ref d).exec x s)) := rfl
   rw [e]
   have ureg j : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).reg j = if j = d+1 then 0 else ((n.code ref d).exec x s).reg j := by
     simp only [P.exec,S.put,Function.update_apply]
   have uwork : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).work = ((n.code ref d).exec x s).work + 1 + ((n.code ref d).exec x s).reg (d+1) := by
     simp only [P.exec,S.put]; omega
   generalize (P.zero (d+1)).exec x ((n.code ref d).exec x s) = u at *
   generalize (n.code ref d).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 2 := ⟨_,rfl⟩
   have cnt : u.reg d = N := by rw [ureg, if_neg (by omega)]; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j hj
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+1) ref) o < d+2 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) u
     (fun k z => z.reg (d+1) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz1,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+1) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨rb,wb⟩ := hb x _ (d+2) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := W.code_spec b x _ (d+2) hρ z
       unfold W.At at sb
       beta_reduce
       have hz' : (P.exec x (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) z).tick 1 = ⟨Function.update ((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1) (((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1)+1),((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).words,((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).work+1+1⟩ := rfl
       rw [hz']
       generalize (W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z = v at *
       have v1 : v.reg (d+1) = z.reg (d+1) := sb.2 (d+1) (by omega)
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       refine ⟨by simp [v1,hz1],fun j hj => ?_,fun j => ?_,?_⟩
       · simp only [Function.update_apply]; rw [if_neg (by omega), sb.2 j (by omega)]; exact hzf j hj
       · simp only [Function.update_apply]; split_ifs
         · omega
         · have := rb j; omega
       · simp only; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨_,_,mr,mw⟩ := main
   rw [cnt] at mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have kA : (rangeK pn pb).eval a = pn.eval a + B := by simp [rangeK, hB]
   have mS := mono (rangeK pn pb) (show a ≤ a+m by omega)
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m)) + 2 by omega)
   have t1 := rn (d+1)
   simp only [rangeP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   exact ⟨fun j => (mr j).trans (by omega),by omega⟩
end Compact.WS
end

-- OAI.Computability.UniqueGames.Model
section

namespace OAI

namespace UniqueGamesTheorem.Foundations.Target

/-- Finite forward and inverse tables make totality and invertibility explicit.
An eventual external encoding only needs to serialize the forward table. -/
structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

def Constraint.satisfied {n q : Nat} (constraint : Constraint n q)
    (labeling : Fin n → Fin q) : Bool :=
  decide (constraint.permutation.images[labeling constraint.source] = labeling constraint.target)

/-- Constraint occurrences are list entries, so repeated parallel edges retain
their multiplicity. No weights are hidden in this representation. -/
structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

def countSatisfied {n q : Nat} (labeling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | constraint :: rest =>
      (if constraint.satisfied labeling then 1 else 0) + countSatisfied labeling rest

end UniqueGamesTheorem.Foundations.Target

namespace UniqueGamesTheorem.BinaryFormula

open UniqueGamesTheorem.Foundations

structure Literal where
  name : Nat
  positive : Bool
  deriving DecidableEq

def Literal.eval (literal : Literal) (assignment : Nat → Bool) : Bool :=
  if literal.positive then assignment literal.name else !(assignment literal.name)

abbrev Clause := Vector Literal 3

def Clause.eval (clause : Clause) (assignment : Nat → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

/-- An ordinary conjunction of three-slot clauses with sparse variable names.
Repeated names and repeated literals are permitted in every clause. -/
structure Formula where
  clauses : List Clause

def Formula.Satisfiable (F : Formula) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ F.clauses, clause.eval assignment = true

end UniqueGamesTheorem.BinaryFormula

namespace UniqueGamesTheorem.BinaryEncoding

open BinaryFormula

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

def parseFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bits, trailing) ← parseFrame rest
      return (b :: bits, trailing)
  | _ => none

/-- Equality with the canonical digits rejects alternate padded encodings. -/
def parseName (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← parseFrame input
  let name := bitsValue digits
  if digits = name.bits then some (name, rest) else none

def parseLiteral : List Bool → Option (Literal × List Bool)
  | sign :: input => do
      let (name, rest) ← parseName input
      return (⟨name, sign⟩, rest)
  | [] => none

def parseClause (input : List Bool) : Option (Clause × List Bool) := do
  let (a, input) ← parseLiteral input
  let (b, input) ← parseLiteral input
  let (c, rest) ← parseLiteral input
  return (#v[a, b, c], rest)

/-- Fuel bounds the number of clause iterations, not the size of any name. -/
def parseClauses : Nat → List Bool → Option (List Clause × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: input => do
      let (clause, input) ← parseClause input
      let (clauses, rest) ← parseClauses fuel input
      return (clause :: clauses, rest)
  | _ + 1, [] => none

def decodeFormula (input : List Bool) : Option Formula := do
  let (clauses, rest) ← parseClauses (input.length + 1) input
  if rest = [] then some ⟨clauses⟩ else none

end UniqueGamesTheorem.BinaryEncoding

namespace UniqueGamesTheorem.BinaryLanguage

open UniqueGamesTheorem.Foundations

def language (input : List Bool) : Prop :=
  ∃ formula, BinaryEncoding.decodeFormula input = some formula ∧ formula.Satisfiable

end UniqueGamesTheorem.BinaryLanguage

namespace UniqueGamesTheorem.Integration.BinaryLinear

abbrev F2 := ZMod 2

abbrev Vector (n : Nat) := Fin n → F2

end UniqueGamesTheorem.Integration.BinaryLinear

namespace UniqueGamesTheorem.Integration.TranslationTarget

open UniqueGamesTheorem.Foundations
open Target

def IsTranslationInstance {q s : Nat} (coordinates : Fin q ≃ BinaryLinear.Vector s)
    (g : Instance q) : Prop :=
  ∀ constraint ∈ g.constraints, ∃ shift : BinaryLinear.Vector s,
    ∀ label : Fin q,
      coordinates (constraint.permutation.images[label]) = coordinates label + shift

end UniqueGamesTheorem.Integration.TranslationTarget

namespace UniqueGamesTheorem.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity

open Target

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

open Turing

/-- Every physical tape has a finite alphabet. Together with `M.kFin`, this
also makes the disjoint union of all physical tape alphabets finite. -/
def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

namespace UniqueGamesTheorem.Explicit.MachineOutputContract

open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators

/-- A canonical orientation from the false side to the true side. Injectivity
is on occurrence indices, so two distinct list entries cannot be parallel even
when their constraint tables are different. -/
structure SimpleBipartite {q : Nat} (game : Instance q) where
  side : Fin game.vertices → Bool
  sourceSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].source = false
  targetSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.constraints.length =>
    (game.constraints[i].source, game.constraints[i].target))

/-- Every parameter, coordinate identification, program, and polynomial is
fixed before the input quantifier. The identity input encoding measures runtime
in the original raw bit length, including sparse binary variable names. -/
structure BinaryGapReduction (ε δ : ℝ) where
  alphabet : Nat
  alphabetAtLeastTwo : 2 ≤ alphabet
  dimension : Nat
  dimensionPositive : 1 ≤ dimension
  coordinates : Fin alphabet ≃ Integration.BinaryLinear.Vector dimension
  construct : List Bool → Instance alphabet
  simpleBipartite : ∀ input, SimpleBipartite (construct input)
  translations : ∀ input,
    Integration.TranslationTarget.IsTranslationInstance coordinates (construct input)
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    Complexity.gameBits construct
  finiteAlphabet : Complexity.MachineFiniteAlphabet.FiniteAlphabet computation.tm
  completeness : ∀ input, BinaryLanguage.language input →
    ∃ labeling, 1 - ε ≤
      (countSatisfied labeling (construct input).constraints : ℝ) /
        (construct input).constraints.length
  soundness : ∀ input, ¬BinaryLanguage.language input →
    ∀ labeling, (countSatisfied labeling (construct input).constraints : ℝ) /
      (construct input).constraints.length ≤ δ

end UniqueGamesTheorem.Explicit.MachineOutputContract

end OAI
end

-- Bridge
section
/- Bridge: a word-stream program over the input bits yields a polynomial-time
FinTM2 certificate for any function whose output is a word list. -/
namespace Compact.WS
open Compact.Reg Cmd Phys Polynomial Turing
abbrev bpWords := OAI.BinPackingGames.Foundations.Complexity.encodeWords
abbrev ugWords := OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords

theorem bp_ug (ws : List Nat) : bpWords ws = ugWords ws := by
 induction ws with
 | nil => rfl
 | cons n ns ih =>
   simp only [bpWords, ugWords, OAI.BinPackingGames.Foundations.Complexity.encodeWords,
     OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords] at *
   rw [ih]; rfl

/-- `Compact.Reg.realize` with an arbitrary input encoding (same proof). -/
noncomputable def realizeG {K : Type} [DecidableEq K] [Fintype K] (p : P K) {A B : Type}
 (ea : A → List Bool) (F : A → B) (enc : B → List Bool) (T : Polynomial Nat)
 (words : ∀ a, bpWords (p.exec (ea a) S.init).words = enc (F a))
 (cost : ∀ a, (p.exec (ea a) S.init).work ≤ T.eval (ea a).length) : TM2ComputableInPolyTime ea enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o ea enc F u
 intro y
 set x := ea y with hx
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F y)).reverse := by change (bpWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   have hc := cost y; rw [← hx] at hc; simp [z]; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X]
 gcongr

/-- Main bridge: a closed word stream whose emitted words encode `eb (f a)`. -/
noncomputable def ofW (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B)
 (h : ∀ a, ugWords (w.eval (ea a) Empty.elim) = eb (f a)) : TM2ComputableInPolyTime ea eb f :=
 let p := W.code Empty.elim 0 w
 realizeG p.finite ea f eb (W.bound w).choose
  (fun a => by
    rw [P.finite_exec]
    have hs := W.code_spec w (ea a) Empty.elim 0 (fun j => nomatch j) S.init
    change bpWords ((p.exec (ea a) S.init).words) = _
    have e : ((S.init : S Nat).reg ∘ (Empty.elim : Empty → Nat)) = Empty.elim := funext (fun j => nomatch j)
    rw [hs.1, bp_ug, e, ← h a]; rfl)
  (fun a => by
    rw [P.finite_exec]
    have hb := (W.bound w).choose_spec (ea a) Empty.elim 0 S.init (ea a).length 0 (fun j => nomatch j) le_rfl (fun j => nomatch j) (fun j => by simp [S.init])
    change (p.exec (ea a) S.init).work ≤ _
    simpa [S.init] using hb.2)
theorem ofW_finite (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (h) :
  ∀ k, Finite ((ofW w ea eb f h).tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
end Compact.WS
end

-- Words
section
/- Random access to the k-th unary word of the input, and finite tables. -/
namespace Compact.WS
open Compact.Reg Turing

namespace E
def rename {α β : Type} (f : α → β) : E α → E β
 | .var a => .var (f a) | .const n => .const n | .len => .len | .read i => .read (rename f i)
 | .bin op a b => .bin op (rename f a) (rename f b) | .cond c y n => .cond (rename f c) (rename f y) (rename f n)
 | .sum n b => .sum (rename f n) (rename (Option.map f) b)

theorem val_rename {α β : Type} (f : α → β) (e : E α) (x) (v : β → Nat) : (e.rename f).val x v = e.val x (v ∘ f) := by
 induction e generalizing β with
 | var a => rfl
 | const n => rfl
 | len => rfl
 | read i ih => simp only [rename,val,ih]
 | bin op a b ia ib => simp only [rename,val,ia,ib]
 | cond c y n ic iy ineg => simp only [rename,val,ic,iy,ineg]
 | sum n b ihn ihb =>
   simp only [rename,val,ihn,ihb]
   apply Finset.sum_congr rfl; intro j _; congr 1; funext o; cases o <;> rfl

def notE (e : E α) : E α := .bin .sub (.const 1) e
def eqE (a b : E α) : E α := .cond (.bin .add (.bin .sub a b) (.bin .sub b a)) (.const 0) (.const 1)
@[simp] theorem val_eqE (a b : E α) (x v) : (eqE a b).val x v = if a.val x v = b.val x v then 1 else 0 := by
 show (if (a.val x v - b.val x v) + (b.val x v - a.val x v) ≠ 0 then 0 else 1) = _
 split_ifs <;> omega
/-- Number of `false` bits strictly before position `j`. -/
def zerosE (j : E α) : E α := .sum j (notE (.read (.var none)))
/-- The `k`-th zero-delimited unary word of the input. -/
def wordE (k : E α) : E α := .sum .len (.bin .mul (.read (.var none)) (eqE (zerosE (.var none)) (k.rename some)))
end E

def bitv (x : List Bool) (j : Nat) : Nat := if x[j]?.getD false then 1 else 0
def zb (x : List Bool) (j : Nat) : Nat := ∑ i ∈ Finset.range j, (1 - bitv x i)
def cntW (x : List Bool) (k : Nat) : Nat := ∑ j ∈ Finset.range x.length, bitv x j * (if zb x j = k then 1 else 0)

theorem val_wordE (k : E α) (x v) : (E.wordE k).val x v = cntW x (k.val x v) := by
 simp only [E.wordE,E.zerosE,E.notE,E.val,E.val_eqE,E.val_rename,Op.eval,cntW,zb,bitv]
 rfl

theorem zb_cons (b : Bool) (x : List Bool) (j : Nat) : zb (b :: x) (j+1) = zb x j + (if b then 0 else 1) := by
 simp only [zb, Finset.sum_range_succ']
 congr 1; cases b <;> rfl

theorem cntW_true (x : List Bool) (k : Nat) : cntW (true :: x) k = (if k = 0 then 1 else 0) + cntW x k := by
 unfold cntW
 rw [List.length_cons, Finset.sum_range_succ']
 have h0 : zb (true :: x) 0 = 0 := rfl
 have b0 : bitv (true :: x) 0 = 1 := rfl
 rw [h0, b0, Nat.add_comm]
 congr 1
 · by_cases hk : k = 0
   · subst hk; simp
   · rw [if_neg (Ne.symm hk), if_neg hk]
 · apply Finset.sum_congr rfl; intro j _
   rw [zb_cons]; rfl

theorem cntW_false (x : List Bool) (k : Nat) : cntW (false :: x) k = if k = 0 then 0 else cntW x (k-1) := by
 simp only [cntW, List.length_cons, Finset.sum_range_succ']
 have : bitv (false :: x) 0 = 0 := rfl
 rw [this, Nat.zero_mul, Nat.add_zero]
 simp only [zb_cons, Bool.false_eq_true, if_false]
 split_ifs with hk
 · apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]; simp
 · apply Finset.sum_congr rfl; intro j _
   have : bitv (false :: x) (j+1) = bitv x j := rfl
   rw [this]; congr 1; congr 1; apply propext; omega

theorem cntW_rep (n : Nat) (x : List Bool) (k : Nat) : cntW (List.replicate n true ++ x) k = (if k = 0 then n else 0) + cntW x k := by
 induction n with
 | zero => simp
 | succ n ih => rw [List.replicate_succ, List.cons_append, cntW_true, ih]; split_ifs <;> omega

theorem cntW_words (ws : List Nat) (k : Nat) : cntW (ugWords ws) k = ws.getD k 0 := by
 induction ws generalizing k with
 | nil => simp [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, cntW]
 | cons n ns ih =>
   simp only [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord, List.append_assoc, List.singleton_append] at ih ⊢
   rw [cntW_rep, cntW_false]
   cases k with
   | zero => simp
   | succ k => simp [ih]

/-- Finite lookup table indexed by an expression. -/
def tabAux (i : E α) : Nat → List Nat → E α
 | _, [] => .const 0
 | off, a :: r => .cond (E.eqE i (.const off)) (.const a) (tabAux i (off+1) r)
def tab (l : List Nat) (i : E α) : E α := tabAux i 0 l

theorem val_tabAux (i : E α) (x v) (l : List Nat) (off : Nat) (h : off ≤ i.val x v) :
  (tabAux i off l).val x v = l.getD (i.val x v - off) 0 := by
 induction l generalizing off with
 | nil => simp [tabAux, E.val]
 | cons a r ih =>
   simp only [tabAux, E.val, E.val_eqE]
   by_cases e : i.val x v = off
   · simp [e]
   · rw [if_neg (by simp [e]), ih (off+1) (by omega)]
     obtain ⟨d, hd⟩ : ∃ d, i.val x v - off = d + 1 := ⟨i.val x v - off - 1, by omega⟩
     rw [hd, show i.val x v - (off+1) = d by omega]; simp

theorem val_tab (l : List Nat) (i : E α) (x v) : (tab l i).val x v = l.getD (i.val x v) 0 := by
 unfold tab; simpa using val_tabAux i x v l 0 (Nat.zero_le _)

end Compact.WS
end

-- OAI.Computability.BinPacking.CookLevin.VerifierCircuit
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/
namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Complexity.CookLevin

structure PolynomialThreeSATReduction (language : List Bool → Prop) where
  reduce : List Bool → Target.Formula
  computation : Turing.TM2ComputableInPolyTime id formulaBits reduce
  correct : ∀ input, language input ↔ (reduce input).Satisfiable

noncomputable def NPVerifier.horizon (verifier : NPVerifier) (inputLength : Nat) : Nat :=
  verifier.computation.time.eval
    (2 * inputLength + verifier.witnessBound.eval inputLength + 1)

end BinPackingGames.Foundations.Complexity.CookLevin
end
end OAI
end

-- CNF
section
/- Independent tableau construction for the OpenAI verifier API. See LICENSE.openai. -/
namespace Window
open OAI.BinPackingGames.Foundations Target
inductive Q (α : Type) where
 | ret (x : α)
 | ask (i : Nat) (yes no : Q α)
 deriving DecidableEq
namespace Q
def run (a : Nat → Bool) : Q α → α
 | .ret x => x
 | .ask i y n => if a i then run a y else run a n
def seq (q : Q α) (f : α → Q β) : Q β := match q with
 | .ret x => f x
 | .ask i y n => .ask i (seq y f) (seq n f)
@[simp] theorem run_seq (q : Q α) (f : α → Q β) (a) : (q.seq f).run a = (f (q.run a)).run a := by
 induction q <;> simp_all [seq,run] <;> split <;> rfl
end Q
abbrev Key := Sum Nat (Q Bool)
local instance : BEq Key := ⟨fun x y => decide (x = y)⟩
local instance : LawfulBEq Key where
  eq_of_beq := by simp [BEq.beq]
  rfl := by simp [BEq.beq]
abbrev Lit := Key × Bool
abbrev Triple := Lit × Lit × Lit
def pos (q : Q Bool) : Lit := (.inr q,true)
def neg (q : Q Bool) : Lit := (.inr q,false)
def gates : Q Bool → List Triple
 | .ret true => []
 | .ret false => let l := neg (.ret false); [(l,l,l)]
 | q@(.ask i y n) => [(neg q,(.inl i,false),pos y),(neg q,(.inl i,true),pos n)] ++ gates y ++ gates n
def litOK (a : Key → Bool) (l : Lit) := a l.1 = l.2
def ok (a : Key → Bool) (t : Triple) := litOK a t.1 ∨ litOK a t.2.1 ∨ litOK a t.2.2
def extA (a : Nat → Bool) : Key → Bool := Sum.elim a (Q.run a)
theorem gate_ok (a) (q : Q Bool) : ∀ t ∈ gates q, ok (extA a) t := by
 induction q with
 | ret x => cases x <;> simp [gates,ok,litOK,neg,extA,Q.run]
 | ask i y n hy hn =>
   simp only [gates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_const]
   intro t ht; rcases ht with ((rfl|rfl)|h)|h
   · cases e : a i <;> simp [ok,litOK,neg,pos,extA,Q.run,e]
   · cases e : a i <;> simp [ok,litOK,neg,pos,extA,Q.run,e]
   · exact hy _ h
   · exact hn _ h
theorem gate_sound (a : Key → Bool) (q : Q Bool) (h : ∀ t ∈ gates q, ok a t) (active : a (.inr q) = true) : q.run (a ∘ Sum.inl) = true := by
 induction q with
 | ret x => cases x <;> simp_all [gates,ok,litOK,neg,Q.run]
 | ask i y n hy hn =>
   simp only [gates,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
   cases e : a (.inl i) <;> simp only [Q.run,Function.comp_apply,e,Bool.false_eq_true,if_false,if_true]
   · apply hn (fun _ ht => h _ (Or.inr ht)); simpa [ok,litOK,neg,pos,active,e] using h _ (Or.inl (Or.inl (Or.inr rfl)))
   · apply hy (fun _ ht => h _ (Or.inl (Or.inr ht))); simpa [ok,litOK,neg,pos,active,e] using h _ (Or.inl (Or.inl (Or.inl rfl)))
def raw (qs : List (Q Bool)) : List Triple := qs.flatMap fun q => (pos q,pos q,pos q) :: gates q
def keys (ts : List Triple) := ts.flatMap fun t => [t.1.1,t.2.1.1,t.2.2.1]
def encode (ts : List Triple) : Formula :=
 let ks := keys ts
 let lit := fun l : Lit => (⟨⟨ks.idxOf l.1, Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩,l.2⟩ : Literal (ks.length+1))
 ⟨_,ts.map fun t => #v[lit t.1,lit t.2.1,lit t.2.2]⟩
theorem enc_correct (ts : List Triple) : (encode ts).Satisfiable ↔ ∃ a, ∀ t ∈ ts, ok a t := by
 classical
 let ks := keys ts
 let idx := fun k : Key => (⟨ks.idxOf k,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩ : Fin (ks.length+1))
 have ev (a : Fin (ks.length+1) → Bool) : (∀ c ∈ (encode ts).clauses, c.eval a = true) ↔ ∀ t ∈ ts, ok (a ∘ idx) t := by
   unfold encode; dsimp only; rw [List.forall_mem_map]
   apply forall_congr'; intro t; apply forall_congr'; intro _
   rcases t with ⟨⟨i,b⟩,⟨j,c⟩,⟨k,d⟩⟩; cases b <;> cases c <;> cases d <;> simp [Clause.eval,Literal.eval,ok,litOK,idx,ks,or_assoc]
 constructor
 · rintro ⟨a,h⟩; exact ⟨_,(ev a).mp h⟩
 · rintro ⟨a,h⟩; let b := fun i : Fin (ks.length+1) => (ks[i.val]?).elim false a
   refine ⟨b,(ev b).mpr ?_⟩
   have eqv (k : Key) (hk : k ∈ ks) : (b ∘ idx) k = a k := by simp [b,idx,List.getElem?_idxOf hk]
   intro t ht; have mem (k : Key) (hh : k ∈ [t.1.1,t.2.1.1,t.2.2.1]) : k ∈ ks := List.mem_flatMap.mpr ⟨t,ht,hh⟩
   simpa only [ok,litOK,eqv _ (mem t.1.1 (by simp)),eqv _ (mem t.2.1.1 (by simp)),eqv _ (mem t.2.2.1 (by simp))] using h t ht
def compile (qs : List (Q Bool)) := encode (raw qs)
theorem compile_correct (qs : List (Q Bool)) : (compile qs).Satisfiable ↔ ∃ a, ∀ q ∈ qs, q.run a = true := by
 rw [compile,enc_correct]; constructor
 · rintro ⟨a,h⟩; refine ⟨a ∘ Sum.inl,fun q hq => gate_sound _ _ (fun t ht => h _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_of_mem _ ht⟩)) ?_⟩
   simpa [ok,litOK,pos] using h _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_cons_self ..⟩)
 · rintro ⟨a,h⟩; refine ⟨extA a,fun t ht => ?_⟩; obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp ht
   rcases List.mem_cons.mp hm with rfl|hh
   · simp [ok,litOK,pos,extA,h q hq]
   · exact gate_ok a q t hh
end Window
end

-- Local
section
namespace Compact.Local
open Turing TM2
variable {K : Type} [DecidableEq K] {G : K → Type} {L S : Type}
abbrev Stacks (G : K → Type) := (k : K) → List (G k)
def join (a b : Stacks G) : Stacks G := fun k => a k ++ b k
def extend (c : Cfg G L S) (b : Stacks G) : Cfg G L S := {c with stk := join c.stk b}
def depth : Stmt G L S → Nat
 | .push _ _ q | .load _ q => depth q
 | .pop _ _ q | .peek _ _ q => depth q + 1
 | .branch _ p q => max (depth p) (depth q)
 | .goto _ | .halt => 0
private theorem upd (a b : Stacks G) (k : K) (xs : List (G k)) :
 Function.update (join a b) k (xs ++ b k) = join (Function.update a k xs) b := by
 funext j; by_cases h : j = k
 · subst j; simp [join]
 · simp [join,h]
private theorem hd {A} (a b : List A) (h : b = [] ∨ 0 < a.length) : (a++b).head? = a.head? := by rcases h with h|h; simp [h]; cases a <;> simp_all
private theorem tl {A} (a b : List A) (h : b = [] ∨ 0 < a.length) : (a++b).tail = a.tail ++ b := by rcases h with h|h; simp [h]; cases a <;> simp_all
theorem locality (q : Stmt G L S) (v : S) (a b : Stacks G) (h : ∀ k, b k = [] ∨ depth q ≤ (a k).length) :
 stepAux q v (join a b) = extend (stepAux q v a) b := by
 induction q generalizing v a with
 | goto | halt => rfl
 | load _ q ih => exact ih _ _ h
 | branch f p q ih jh =>
   cases e : f v <;> simp only [stepAux,e,cond_false,cond_true] <;> first | apply ih | apply jh
   all_goals intro k; specialize h k; simp [depth] at h; tauto
 | push k f q ih =>
   simp only [stepAux]; rw [show f v :: join a b k = (f v :: a k) ++ b k from rfl,upd]; apply ih
   intro j; by_cases e : j = k
   · subst j; simpa [depth] using (h k).imp_right (fun t => Nat.le_trans t (Nat.le_succ _))
   · simpa [e,depth] using h j
 | peek k f q ih =>
   have H := (h k).imp_right (fun t => Nat.zero_lt_of_lt (Nat.lt_of_succ_le t))
   simp only [stepAux, show (join a b k).head? = (a k).head? from hd _ _ H]; apply ih
   intro j; exact (h j).imp_right (fun t => Nat.le_of_succ_le t)
 | pop k f q ih =>
   have H := (h k).imp_right (fun t => Nat.zero_lt_of_lt (Nat.lt_of_succ_le t))
   simp only [stepAux, show (join a b k).head? = (a k).head? from hd _ _ H, show (join a b k).tail = (a k).tail ++ b k from tl _ _ H,upd]; apply ih
   intro j; by_cases e : j = k
   · subst j; simp; apply (h k).imp_right; simp [depth]; omega
   · simpa [e] using (h j).imp_right (fun t => Nat.le_of_succ_le t)
theorem truncate_step (q : Stmt G L S) (v : S) (s : Stacks G) (D : Nat) (hD : depth q ≤ D) :
 stepAux q v s = extend (stepAux q v (fun k => (s k).take D)) (fun k => (s k).drop D) := by
 have e := locality q v (fun k => (s k).take D) (fun k => (s k).drop D) (by
   intro k; by_cases h : (s k).length ≤ D
   · exact Or.inl (List.drop_eq_nil_of_le h)
   · right; simp; omega)
 have hj : join (fun k => (s k).take D) (fun k => (s k).drop D) = s := by
   funext k; exact List.take_append_drop _ _
 rw [hj] at e; exact e
end Compact.Local
end

-- Symbolic
section
/- Symbolic execution of one bounded local transition. -/
namespace Window
open Turing TM2
abbrev Tape (M : FinTM2) := (k : M.K) → Nat → Q (Option (M.Γ k))
structure View (M : FinTM2) where
 l : Option M.Λ
 v : M.σ
 s : Tape M
variable {M : FinTM2}
def sstep (q : Stmt M.Γ M.Λ M.σ) (v : M.σ) (s : Tape M) : Q (View M) := match q with
 | .push k f p => sstep p v (Function.update s k (fun | 0 => .ret (some (f v)) | i+1 => s k i))
 | .peek k f p => (s k 0).seq fun x => sstep p (f v x) s
 | .pop k f p => (s k 0).seq fun x => sstep p (f v x) (Function.update s k (fun i => s k (i+1)))
 | .load f p => sstep p (f v) s
 | .branch f p r => if f v then sstep p v s else sstep r v s
 | .goto f => .ret ⟨some (f v),v,s⟩
 | .halt => .ret ⟨none,v,s⟩
def agrees (a : Nat → Bool) (s : Tape M) (c : Compact.Local.Stacks M.Γ) (n : Nat) := ∀ k i, i < n → (s k i).run a = (c k)[i]?
def matchV (a) (r : View M) (c : M.Cfg) (n) := r.l = c.l ∧ r.v = c.var ∧ agrees a r.s c.stk n
theorem shrink {a s c n m} (h : @agrees M a s c n) (le : m ≤ n) : agrees a s c m := fun k i hi => h k i (lt_of_lt_of_le hi le)
private theorem z {α} (l : List α) : l[0]? = l.head? := by cases l <;> rfl
open Compact.Local in
theorem step_correct (a) (q : Stmt M.Γ M.Λ M.σ) (v s c n) (h : agrees a s c (n + depth q)) : matchV a ((sstep q v s).run a) (stepAux q v c) n := by
 induction q generalizing s c v with
 | goto | halt => exact ⟨rfl,rfl,h⟩
 | load f p ih => exact ih _ _ _ h
 | branch f p r ih jh =>
   cases e : f v <;> simp [sstep,stepAux,e] <;> first | apply ih | apply jh
   all_goals apply shrink h; simp [depth]
 | push k f p ih =>
   apply ih; intro j i hi; by_cases hj : j = k
   · subst j; cases i with
     | zero => simp [Q.run]
     | succ i => simpa using h k i (by simpa [depth] using (Nat.lt_trans (Nat.lt_succ_self _) hi))
   · simpa [hj] using h j i hi
 | peek k f p ih =>
   have hh := h k 0 (by simp [depth]); simp [sstep,hh,z,stepAux] at *; apply ih; apply shrink h; simp [depth]
 | pop k f p ih =>
   have hh := h k 0 (by simp [depth]); simp only [z] at hh
   simp only [sstep,Q.run_seq,hh,stepAux]; apply ih; intro j i hi; by_cases hj : j = k
   · subst j; simpa [List.getElem?_tail] using h k (i+1) (by simp [depth]; omega)
   · simpa [hj] using h j i (by simp [depth]; omega)
def tick (M : FinTM2) (c : M.Cfg) : M.Cfg := match c.l with
 | none => c
 | some l => stepAux (M.m l) c.var c.stk
def next (r : View M) : Q (View M) := match r.l with
 | none => .ret r
 | some l => sstep (M.m l) r.v r.s
noncomputable def loss (M : FinTM2) := @Finset.univ M.Λ M.ΛFin |>.sup fun l => Compact.Local.depth (M.m l)
theorem next_correct (a) (r : View M) (c n) (h : matchV a r c (n+loss M)) : matchV a ((next r).run a) (tick M c) n := by
 letI := M.ΛFin
 obtain ⟨hl,hv,hs⟩ := h; cases e : c.l with
 | none => simp only [next,hl,e,Q.run,tick]; exact ⟨hl,hv,shrink hs (by omega)⟩
 | some l => simp only [next,hl,e,tick,hv]; apply step_correct; apply shrink hs; apply Nat.add_le_add_left; exact Finset.le_sup (f := fun l => Compact.Local.depth (M.m l)) (Finset.mem_univ l)
end Window
end

-- Rows
section
namespace Window
open Turing TM2
noncomputable section
abbrev Slot := Nat × Nat × Nat × Nat
def addr (s : Slot) (i : Nat) := Encodable.encode (s,i)
def writer (f : Slot → Nat) (n : Nat) := (((Encodable.decode n : Option (Slot × Nat))).map fun p => decide (f p.1 = p.2)).getD false
@[simp] theorem writer_addr (f s i) : writer f (addr s i) = decide (f s = i) := by simp only [writer,addr,Encodable.encodek,Option.map_some,Option.getD_some]
def pick (s : Slot) (code : α → Nat) (d : α) : List α → Q α
 | [] => .ret d
 | x::xs => .ask (addr s (code x)) (.ret x) (pick s code d xs)
theorem pick_hit (f : Slot → Nat) (s) (code : α → Nat) (inj : Function.Injective code) (d x) (xs : List α) (hx : x ∈ xs) (hf : f s = code x) : (pick s code d xs).run (writer f) = x := by
 induction xs with
 | nil => simp at hx
 | cons y ys ih =>
   by_cases e : x = y
   · subst y; simp [pick,Q.run,hf]
   · simp [pick,Q.run,hf,inj.eq_iff,e,ih (List.mem_cons.mp hx |>.resolve_left e)]
def num [Fintype α] (x : α) : Nat := (Fintype.equivFin α x).val
def all (α) [Fintype α] := List.ofFn (Fintype.equivFin α).symm
@[simp] theorem mem_all [Fintype α] (x : α) : x ∈ all α := by exact List.mem_ofFn.mpr ⟨_,(Fintype.equivFin α).symm_apply_apply x⟩
def readVal [Fintype α] (s : Slot) (d : α) := pick s num d (all α)
theorem read_hit [Fintype α] (f : Slot → Nat) (s) (d x : α) (h : f s = num x) : (readVal s d).run (writer f) = x := pick_hit f s _ ((Fin.val_injective).comp (Fintype.equivFin α).injective) _ _ _ (mem_all x) h
variable (M : FinTM2) [A : ∀ k, Fintype (M.Γ k)]
local instance kFinI1 (M : Turing.FinTM2) : Fintype M.K := M.kFin
local instance ΛFinI1 (M : Turing.FinTM2) : Fintype M.Λ := M.ΛFin
local instance σFinI1 (M : Turing.FinTM2) : Fintype M.σ := M.σFin
def row (t : Nat) : Q (View M) := (readVal (2,t,0,0) (none : Option M.Λ)).seq fun l => (readVal (3,t,0,0) M.initialState).seq fun v => .ret ⟨l,v,fun k i => readVal (4,t,num k,i) none⟩
def store (cs : Nat → M.Cfg) (w : List Bool) : Slot → Nat
 | (0,_,_,_) => w.length
 | (1,_,_,i) => if w[i]?.getD false then 1 else 0
 | (2,t,_,_) => num (cs t).l
 | (3,t,_,_) => num (cs t).var
 | (4,t,k,i) => if h : k < Fintype.card M.K then let j := (Fintype.equivFin M.K).symm ⟨k,h⟩; num ((cs t).stk j)[i]? else 0
 | _ => 0
theorem row_hit (cs w t n) : matchV (writer (store M cs w)) ((row M t).run (writer (store M cs w))) (cs t) n := by
 let f := store M cs w
 have hl := read_hit f (2,t,0,0) none (cs t).l rfl
 have hv := read_hit f (3,t,0,0) M.initialState (cs t).var rfl
 simp only [row,Q.run_seq,Q.run]; refine ⟨hl,hv,?_⟩; intro k i _
 apply read_hit; simp [store,num]; exact congrArg (fun j : M.K => num ((cs t).stk j)[i]?) ((Fintype.equivFin M.K).symm_apply_apply k)
def same [DecidableEq α] (x y : Q α) : Q Bool := x.seq fun u => y.seq fun v => .ret (decide (u=v))
@[simp] theorem same_run [DecidableEq α] (x y : Q α) (a) : (same x y).run a = true ↔ x.run a = y.run a := by simp [same,Q.run]
def field (x : Q (View M)) (f : View M → α) := x.seq fun c => .ret (f c)
def cell (x : Q (View M)) (k i) := x.seq fun c => c.s k i
def equalRows (x y : Q (View M)) (b : Nat) : List (Q Bool) := by classical exact
 [same (field M x View.l) (field M y View.l),same (field M x View.v) (field M y View.v)] ++ (all M.K).flatMap fun k => (List.range b).map fun i => same (cell M x k i) (cell M y k i)
theorem equal_spec (x y : Q (View M)) (a b) : (∀ q ∈ equalRows M x y b, q.run a = true) ↔
 (x.run a).l = (y.run a).l ∧ (x.run a).v = (y.run a).v ∧ ∀ k i, i < b → ((x.run a).s k i).run a = ((y.run a).s k i).run a := by
 classical
 unfold equalRows
 rw [List.forall_mem_append]; simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,List.forall_mem_flatMap,List.forall_mem_map,mem_all,true_implies,List.mem_range,same_run,field,cell,Q.run_seq,Q.run,and_assoc]
theorem equal_transfer (x y : Q (View M)) (a b c) (hx : matchV a (x.run a) c b) : (∀ q ∈ equalRows M x y b, q.run a = true) ↔ matchV a (y.run a) c b := by
 rw [equal_spec]; unfold matchV agrees at *; obtain ⟨hl,hv,hs⟩ := hx; constructor <;> rintro ⟨ll,vv,ss⟩ <;> refine ⟨by grind,by grind,fun k i hi => ?_⟩ <;> specialize hs k i hi <;> specialize ss k i hi <;> grind
end
end Window
end

-- Input
section
namespace Window
open Turing OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
variable (V : NPVerifier) (x : List Bool)
abbrev tm := V.computation.tm
abbrev bound := V.witnessBound.eval x.length
def sizeQ : Q (Fin (bound V x + 1)) := pick (0,0,0,0) Fin.val 0 (List.finRange _)
def bits (n : Nat) : List (Q Bool) := (List.range n).map fun i => .ask (addr (1,0,0,i) 1) (.ret true) (.ret false)
def witness (a) := (bits ((sizeQ V x).run a).val).map (Q.run a)
theorem witness_le (a) : (witness V x a).length ≤ bound V x := by simp [witness,bits]; exact Nat.le_of_lt_succ ((sizeQ V x).run a).isLt
local instance : ∀ k, Fintype ((tm V).Γ k) := V.finiteAlphabet
theorem witness_hit (cs w) (h : w.length ≤ bound V x) : witness V x (writer (store (tm V) cs w)) = w := by
 let n : Fin (bound V x+1) := ⟨w.length,by omega⟩
 have hh : (sizeQ V x).run (writer (store (tm V) cs w)) = n := pick_hit _ _ _ Fin.val_injective _ n _ (by simp) rfl
 apply List.ext_getElem <;> simp [witness,hh,bits,n,Q.run,store,List.getElem?_eq_getElem] <;> intros <;> simp_all [List.getElem?_eq_getElem]
def inputQ (w : List (Q Bool)) := ((encodeWord x.length ++ x).map Q.ret) ++ w
def optQ : Option (Q α) → Q (Option α)
 | none => .ret none
 | some q => q.seq fun z => .ret (some z)
theorem getQ (l : List (Q α)) (i : Nat) (a) : (optQ l[i]?).run a = (l.map (Q.run a))[i]? := by simp [List.getElem?_map]; cases l[i]? <;> simp [optQ,Q.run]
def initView (w : List (Q Bool)) : View (tm V) where
 l := some (tm V).main
 v := (tm V).initialState
 s k i := if e : k = (tm V).k₀ then e.symm ▸ ((optQ (inputQ x w)[i]?).seq fun b => .ret (b.map V.computation.inputAlphabet.invFun)) else .ret none
def start := (sizeQ V x).seq fun n => Q.ret (initView V x (bits n.val))
def initial (w) := initList (tm V) ((pairBits (x,w)).map V.computation.inputAlphabet.invFun)
theorem start_match (a n) : matchV a ((start V x).run a) (initial V x (witness V x a)) n := by
 simp only [start,Q.run_seq,Q.run]; refine ⟨rfl,rfl,?_⟩; intro k i _; by_cases e : k = (tm V).k₀
 · subst k; simp [initView,initial,initList,getQ,Q.run,inputQ,witness,pairBits,List.map_append,List.map_map,Function.comp_def,List.append_assoc]; rw [← List.getElem?_map]; simp [List.map_append,List.map_map,Function.comp_def]
 · simp [initView,initial,initList,e,Q.run]
def hist (w) (t : Nat) := (tick (tm V))^[t] (initial V x w)
private theorem none_iter (M : FinTM2) (n : Nat) : (flip Bind.bind M.step)^[n] (none : Option M.Cfg) = none := by
 induction n with
 | zero => rfl
 | succ n ih => exact ih
private theorem tick_iter (M : FinTM2) (n : Nat) (c d : M.Cfg) (h : (flip Bind.bind M.step)^[n] (some c) = some d) : (tick M)^[n] c = d := by
 induction n generalizing c with
 | zero => simpa using h
 | succ n ih =>
   rw [Function.iterate_succ_apply] at h ⊢; rcases c with ⟨l,v,s⟩; cases l with
   | none => change (flip Bind.bind M.step)^[n] none = some d at h; rw [none_iter] at h; contradiction
   | some l => exact ih _ h
abbrev horizon := V.horizon x.length
def finish (b : Bool) := haltList (tm V) [V.computation.outputAlphabet.invFun b]
private theorem monoP (p : Polynomial Nat) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
 induction p using Polynomial.induction_on' with
 | add _ _ ha hb => simpa using Nat.add_le_add ha hb
 | monomial n c => simp only [Polynomial.eval_monomial]; gcongr
theorem hist_last (w) (hw : w.length ≤ bound V x) : hist V x w (horizon V x) = finish V (V.verify (x,w)) := by
 let o := V.computation.outputsFun (x,w)
 have e := tick_iter _ o.steps _ _ o.evals_in_steps
 have hn : o.steps ≤ horizon V x := o.steps_le_m.trans (monoP _ (by change (pairBits (x,w)).length ≤ 2*x.length+bound V x+1; simp [pairBits,encodeWord]; omega))
 obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
 unfold hist; rw [hj,Nat.add_comm,Function.iterate_add_apply]; change (tick (tm V))^[j] ((tick (tm V))^[o.steps] _) = _
 rw [show (tick (tm V))^[o.steps] (initial V x w) = finish V (V.verify (x,w)) from e]
 exact Function.iterate_fixed (f := tick (tm V)) (by rfl) j
end
end Window
end

-- Tableau
section
/- Direct bounded-window reduction for the OpenAI NPVerifier API. See LICENSE.openai. -/
namespace Window
open Turing OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
variable (V : NPVerifier) (x : List Bool)
local instance : ∀ k, Fintype ((tm V).Γ k) := V.finiteAlphabet
def width (t : Nat) := (horizon V x - t) * loss (tm V) + 1
def trans (t : Nat) := equalRows (tm V) ((row (tm V) t).seq next) (row (tm V) (t+1)) (width V x (t+1))
def out := by classical exact same (cell (tm V) (row (tm V) (horizon V x)) (tm V).k₁ 0) (.ret (some (V.computation.outputAlphabet.invFun true)))
def tests := equalRows (tm V) (start V x) (row (tm V) 0) (width V x 0) ++ ((List.range (horizon V x)).flatMap (trans V x) ++ [out V x])
def formula := compile (tests V x)
def Good (a : Nat → Bool) (t : Nat) := matchV a ((row (tm V) t).run a) (hist V x (witness V x a) t) (width V x t)
private theorem trans_good (a t) (ht : t < horizon V x) (g : Good V x a t) : (∀ q ∈ trans V x t, q.run a = true) ↔ Good V x a (t+1) := by
 apply equal_transfer; rw [Q.run_seq]; unfold hist; rw [Function.iterate_succ_apply']; apply next_correct
 have eqw : width V x (t+1) + loss (tm V) = width V x t := by
   unfold width; rw [show horizon V x-t = (horizon V x-(t+1))+1 by omega,Nat.add_mul]; omega
 rwa [eqw]
private theorem out_good (a) (g : Good V x a (horizon V x)) : (out V x).run a = true ↔ V.verify (x,witness V x a) = true := by
 have hh := g.2.2 (tm V).k₁ 0 (by simp [width]); rw [hist_last _ _ _ (witness_le ..)] at hh
 simp only [finish,haltList,dif_pos rfl,List.getElem?_cons_zero] at hh
 simpa [out,cell,Q.run,hh] using (show _ ↔ _ from (Iff.rfl : V.verify (x,witness V x a) = true ↔ _))
theorem correct (V : NPVerifier) (x : List Bool) : V.Accepts x ↔ (formula V x).Satisfiable := by
 rw [formula,compile_correct]; constructor
 · rintro ⟨w,hw,hv⟩
   let cs := hist V x w
   let a := writer (store (tm V) cs w)
   have he : witness V x a = w := witness_hit V x cs w hw
   have g (t) : Good V x a t := by unfold Good; rw [he]; exact row_hit _ cs w t _
   refine ⟨a,?_⟩; unfold tests; rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_flatMap]; refine ⟨(equal_transfer _ _ _ _ _ _ (start_match ..)).mpr (g 0),?_,?_⟩
   · intro t ht; exact (trans_good V x a t (List.mem_range.mp ht) (g t)).mpr (g _)
   · simpa using (out_good V x a (g _)).mpr (he ▸ hv)
 · rintro ⟨a,h⟩; unfold tests at h; rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_flatMap] at h
   have g (t) (ht : t ≤ horizon V x) : Good V x a t := by
     induction t with
     | zero => exact (equal_transfer _ _ _ _ _ _ (start_match ..)).mp h.1
     | succ t ih => exact (trans_good _ _ _ _ (by omega) (ih (by omega))).mp (h.2.1 _ (List.mem_range.mpr (by omega)))
   exact ⟨_,witness_le ..,(out_good _ _ _ (g _ le_rfl)).mp (h.2.2 _ (by simp))⟩
end
end Window
end

-- Numbered
section
/- Independent streaming tableau numbering for the OpenAI verifier API. See LICENSE.openai. -/
namespace Window.Stream
open OAI.BinPackingGames.Foundations Target Complexity
abbrev L := Nat × Bool
abbrev T := L × L × L
def holds (a : Nat → Bool) (t : T) := a t.1.1 = t.1.2 ∨ a t.2.1.1 = t.2.1.2 ∨ a t.2.2.1 = t.2.2.2
def nodes : Q Bool → List (Q Bool)
 | q@(.ret _) => [q]
 | q@(.ask _ y n) => q :: nodes y ++ nodes n
def gate (i : Nat) (b : Bool) : L := (2*i+1,b)
def inp (i : Nat) (b : Bool) : L := (2*i,b)
def unit (l : L) : T := (l,l,l)
def body (i : Nat) : Q Bool → List T
 | .ret true => []
 | .ret false => [unit (gate i false)]
 | .ask j y n => [(gate i false,inp j false,gate (i+1) true), (gate i false,inp j true,gate (i+1+(nodes y).length) true)] ++ body (i+1) y ++ body (i+1+(nodes y).length) n
def forest (i : Nat) : List (Q Bool) → List T
 | [] => []
 | q :: qs => unit (gate i true) :: body i q ++ forest (i+(nodes q).length) qs
def on (a : Nat → Bool) (i : Nat) (ns : List (Q Bool)) := ∀ j q, ns[j]? = some q → a (2*(i+j)+1) = q.run (fun k => a (2*k))
private theorem splitOn {a i xs ys} (h : on a i (xs++ys)) : on a i xs ∧ on a (i+xs.length) ys := by
 constructor
 · intro j q hj; apply h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
   exact hj
 · intro j q hj; rw [Nat.add_assoc]; apply h; simp [List.getElem?_append_right,hj]
private theorem consOn {a i q ns} (h : on a i (q::ns)) : a (2*i+1) = q.run (fun k => a (2*k)) ∧ on a (i+1) ns := by
 refine ⟨by simpa using h 0 q rfl, ?_⟩; intro j p hp; simpa [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) p hp
private theorem rootOn {a i q} (h : on a i (nodes q)) : a (2*i+1) = q.run (fun k => a (2*k)) := by cases q <;> exact (consOn h).1
theorem completeBody (a i q) (h : on a i (nodes q)) : ∀ t ∈ body i q, holds a t := by
 induction q generalizing i with
 | ret b => cases b <;> simp_all [body,unit,gate,holds,rootOn h,Q.run]
 | ask j y n hy hn =>
   obtain ⟨hr,hs⟩ := consOn h; obtain ⟨sy,sn⟩ := splitOn hs
   simp only [body,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
   refine ⟨⟨⟨?_,?_⟩,hy _ sy⟩, hn _ sn⟩ <;> cases e : a (2*j) <;> simp [holds,gate,inp,hr,Q.run,e,rootOn sy,rootOn sn]

theorem soundBody (a i q) (h : ∀ t ∈ body i q, holds a t) (act : a (2*i+1) = true) : q.run (fun k => a (2*k)) = true := by
 induction q generalizing i with
 | ret b => cases b <;> simp_all [body,holds,unit,gate,Q.run]
 | ask j y n hy hn =>
   simp only [body,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] at h
   cases e : a (2*j) <;> simp [Q.run,e]
   · apply hn _ h.2; simpa [holds,gate,inp,act,e] using h.1.1.2
   · apply hy _ h.1.2; simpa [holds,gate,inp,act,e] using h.1.1.1

theorem forest_iff (qs : List (Q Bool)) : (∃ a, ∀ t ∈ forest 0 qs, holds a t) ↔ ∃ b, ∀ q ∈ qs, q.run b = true := by
 constructor
 · rintro ⟨a,h⟩; refine ⟨fun j => a (2*j),?_⟩; generalize ei : 0 = i at h; clear ei
   induction qs generalizing i with
   | nil => simp
   | cons q qs ih =>
     simp only [forest,List.forall_mem_cons,List.forall_mem_append] at h
     exact List.forall_mem_cons.mpr ⟨soundBody _ _ _ h.1.2 (by simpa [holds,unit,gate] using h.1.1),ih _ h.2⟩
 · rintro ⟨b,h⟩
   let ns := qs.flatMap nodes
   let a := fun i : Nat => if i%2=0 then b (i/2) else (ns[i/2]?).elim false (Q.run b)
   have he (j) : a (2*j) = b j := by simp [a]
   have hn : on a 0 ns := by intro j q hj; simp [a,show (2*j+1)/2=j by omega,hj,he]
   refine ⟨a,?_⟩; change on a 0 (qs.flatMap nodes) at hn
   generalize ei : 0 = i at hn ⊢; clear ei; clear_value a; clear ns; induction qs generalizing i with
   | nil => simp [forest]
   | cons q qs ih =>
     obtain ⟨hy,hs⟩ := splitOn hn
     simp only [forest,List.forall_mem_cons,List.forall_mem_append]; refine ⟨⟨?_,completeBody _ _ _ hy⟩,ih (fun p hp => h p (.tail _ hp)) _ hs⟩
     simp [holds,unit,gate,rootOn hy,he,h q (.head _)]

def span (t : T) := t.1.1 + t.2.1.1 + t.2.2.1
abbrev limit (ts : List T) := (ts.map span).sum+1
def mkLit (v : Nat) (l : L) : Literal (v+1) := ⟨⟨min l.1 v,by omega⟩,l.2⟩
def pack (ts : List T) : Formula := ⟨limit ts, ts.map fun t => #v[mkLit _ t.1,mkLit _ t.2.1,mkLit _ t.2.2]⟩
private theorem leSum (t : T) (ts : List T) (h : t ∈ ts) : span t ≤ (ts.map span).sum := by induction ts with | nil => simp at h | cons s ss ih => rcases List.mem_cons.mp h with rfl|hh <;> simp <;> first | omega | exact (ih hh).trans (Nat.le_add_left ..)
private theorem bounds (t : T) (ts : List T) (h : t ∈ ts) : t.1.1 ≤ (ts.map span).sum ∧ t.2.1.1 ≤ (ts.map span).sum ∧ t.2.2.1 ≤ (ts.map span).sum := by have := leSum _ _ h; change t.1.1+t.2.1.1+t.2.2.1 ≤ _ at this; omega
private theorem evalPack (ts : List T) (a : Nat → Bool) : (∀ c ∈ (pack ts).clauses, c.eval (fun i => a i.val) = true) ↔ ∀ t ∈ ts, holds a t := by
 unfold pack; dsimp only; rw [List.forall_mem_map]; apply forall_congr'; intro t; apply forall_congr'; intro ht
 obtain ⟨hu,hv,hw⟩ := bounds _ _ ht
 rcases t with ⟨⟨u,p⟩,⟨v,q⟩,⟨w,r⟩⟩; cases p <;> cases q <;> cases r <;> simp_all [Clause.eval,Literal.eval,mkLit,holds,or_assoc,min_eq_left]
theorem pack_iff (ts : List T) : (pack ts).Satisfiable ↔ ∃ a, ∀ t ∈ ts, holds a t := by
 constructor
 · rintro ⟨a,h⟩; let b := fun j : Nat => a ⟨min j ((ts.map span).sum),by change _ < (ts.map span).sum+1; omega⟩; refine ⟨b,(evalPack _ _).mp ?_⟩
   have he (i : Fin (limit ts)) : b i.val = a i := by unfold b; apply congrArg a; apply Fin.ext; exact min_eq_left (Nat.le_of_lt_succ i.isLt)
   have e : (fun i : Fin (limit ts) => b i.val) = a := funext he
   exact e.symm ▸ h
 · rintro ⟨a,h⟩; exact ⟨_,(evalPack _ _).mpr h⟩
def words (t : T) := [t.1.1,if t.1.2 then 1 else 0,t.2.1.1,if t.2.1.2 then 1 else 0,t.2.2.1,if t.2.2.2 then 1 else 0]
theorem pack_words (ts : List T) : formulaWords (pack ts) = [limit ts,ts.length] ++ ts.flatMap words := by
 simp only [formulaWords,pack,List.length_map,List.flatMap_map]; congr 1
 apply List.flatMap_congr; intro t ht; obtain ⟨ha,hb,hc⟩ := bounds _ _ ht
 simp [Function.comp_def,clauseWords,literalWords,mkLit,words,min_eq_left ha,min_eq_left hb,min_eq_left hc]
noncomputable def formula' (V x) := pack (forest 0 (tests V x))
theorem equiv_formula (V x) : (formula' V x).Satisfiable ↔ (Window.formula V x).Satisfiable := by rw [formula',pack_iff,forest_iff,Window.formula,compile_correct]
end Window.Stream
end

-- ClauseReg
section
/- Register back end for numbered tableau clauses. See LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg
variable {K : Type} [DecidableEq K]
private theorem iterInc (x : List Bool) (r : K) (s : S K) (n : Nat) : (fun t => ((P.inc r).exec x t).tick 1)^[n] s = ⟨Function.update s.reg r (s.reg r+n),s.words,s.work+2*n⟩ := by
 induction n with
 | zero => simp [Function.update_eq_self]
 | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.mul_succ,Nat.add_assoc]

def accumulate (dst src : K) : P K := .repeatN src (.inc dst)
theorem accumulate_exec (dst src : K) (x) (s : S K) : (accumulate dst src).exec x s = ⟨Function.update s.reg dst (s.reg dst+s.reg src),s.words,s.work+1+3*s.reg src⟩ := by
 unfold accumulate; rw [P.exec,iterInc]; simp only [S.tick]; congr 1; omega

inductive Pass | header | data
structure Ports (K : Type) where
 sum : K
 count : K
 z : K
 one : K

def regClause (p : Ports K) (phase : Pass) (u v w : K × Bool) : P K :=
 let bit := fun (b : Bool) => if b then p.one else p.z
 let lit := fun l : K × Bool => P.seq (.emit l.1) (.emit (bit l.2))
 match phase with
 | .header => .seq (accumulate p.sum u.1) (.seq (accumulate p.sum v.1) (.seq (accumulate p.sum w.1) (.inc p.count)))
 | .data => .seq (lit u) (.seq (lit v) (lit w))
def evalReg (s : S K) (u : K × Bool) : L := (s.reg u.1,u.2)
theorem regClause_data (x) (s : S K) (p : Ports K) (hz : s.reg p.z = 0) (ho : s.reg p.one = 1) (u v w : K × Bool) :
 let t := (evalReg s u,evalReg s v,evalReg s w)
 let s' := (regClause p .data u v w).exec x s
 s'.reg = s.reg ∧ s'.words = s.words ++ words t ∧ s'.work ≤ s.work + span t + 9 := by
 rcases u with ⟨u,b⟩; rcases v with ⟨v,c⟩; rcases w with ⟨w,d⟩; cases b <;> cases c <;> cases d <;> simp [regClause,P.exec,words,evalReg,span,hz,ho,List.append_assoc] <;> omega

theorem regClause_header (x) (s : S K) (p : Ports K) (u v w : K × Bool)
 (hc : p.count ≠ p.sum) (hv : v.1 ≠ p.sum) (hw : w.1 ≠ p.sum) :
 let t := (evalReg s u,evalReg s v,evalReg s w)
 let s' := (regClause p .header u v w).exec x s
 s'.reg = Function.update (Function.update s.reg p.sum (s.reg p.sum + span t)) p.count (s.reg p.count+1) ∧ s'.words = s.words ∧ s'.work = s.work+4+3*span t := by
 simp [regClause,P.exec,accumulate_exec,Function.update_of_ne hv,Function.update_of_ne hw,Function.update_of_ne hc,Function.update_idem,span,evalReg,S.put,Nat.add_assoc,Nat.mul_add]; omega
end Window.Stream
end

-- IndexReg
section
/- Arithmetic macros for numbered tableau indices. See LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg
variable {K : Type} [DecidableEq K]
def copyReg (d r : K) : P K := .seq (.zero d) (accumulate d r)
theorem copy_exec (x) (s : S K) {d r} (h : r ≠ d) : (copyReg d r).exec x s = ⟨Function.update s.reg d (s.reg r),s.words,s.work+2+s.reg d+3*s.reg r⟩ := by
 simp [copyReg,P.exec,S.put,accumulate_exec,Function.update_of_ne h,Function.update_idem]; omega

def minusReg (d r : K) : P K := .repeatN r (.dec d)
theorem minus_exec (x) (s : S K) (d r : K) : (minusReg d r).exec x s = ⟨Function.update s.reg d (s.reg d - s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 have aux (t : S K) (n : Nat) : (fun u => ((P.dec d).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d-n),t.words,t.work+2*n⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.sub_sub,Nat.mul_succ,Nat.add_assoc]
 unfold minusReg; rw [P.exec,aux]; simp only [S.tick]; congr 1; omega

def maddReg (d a b : K) : P K := .repeatN a (accumulate d b)
theorem madd_exec (x) (s : S K) (d a b : K) (hb : b ≠ d) : (maddReg d a b).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg a*s.reg b),s.words,s.work+1+s.reg a+s.reg a*(2+3*s.reg b)⟩ := by
 have aux (t : S K) (n : Nat) : (fun u => ((accumulate d b).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d+n*t.reg b),t.words,t.work+n*(2+3*t.reg b)⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih,accumulate_exec]; simp [Function.update_of_ne hb,S.tick,Function.update_idem,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega
 unfold maddReg; rw [P.exec,aux]; simp [S.tick,Nat.add_assoc]

inductive E (α : Type) where
 | var (a : α) | const (n : Nat) | len | read (i : E α)
 | add (a b : E α) | sub (a b : E α) | mul (a b : E α) | cond (c y n : E α)
namespace E
def val (x : List Bool) (v : α → Nat) : E α → Nat
 | .var a => v a | .const n => n | .len => x.length | .read i => if x[val x v i]?.getD false then 1 else 0
 | .add a b => val x v a + val x v b | .sub a b => val x v a - val x v b | .mul a b => val x v a * val x v b | .cond c a b => if val x v c ≠ 0 then val x v a else val x v b
def pair (a b : E α) := cond (sub b a) (add (mul b b) a) (add (add (mul a a) a) b)
@[simp] theorem val_pair (x v) (a b : E α) : (pair a b).val x v = Nat.pair (a.val x v) (b.val x v) := by simp [pair,val,Nat.pair,Nat.sub_eq_zero_iff_le,not_le]

def addrE (kind t k i tag : E α) : E α := pair (pair kind (pair t (pair k i))) tag
@[simp] theorem val_addrE (x v) (kind t k i tag : E α) : (addrE kind t k i tag).val x v = addr (kind.val x v,t.val x v,k.val x v,i.val x v) (tag.val x v) := by simp [addrE]; rfl
end E
end Window.Stream
end

-- TransitionTree
section
/- Fixed arithmetic decision trees for the numbered tableau. See LICENSE.openai. -/
namespace Window.Stream
inductive Tree (α β : Type) where
 | ret (b : β)
 | ask (e : E α) (yes no : Tree α β)
 | cond (e : E α) (yes no : Tree α β)
namespace Tree
def eval (x : List Bool) (v : α → Nat) : Tree α β → Q β
 | .ret b => .ret b
 | .ask e y n => .ask (e.val x v) (eval x v y) (eval x v n)
 | .cond e y n => if e.val x v ≠ 0 then eval x v y else eval x v n
def bind (q : Tree α β) (f : β → Tree α γ) : Tree α γ := match q with
 | .ret b => f b
 | .ask e y n => .ask e (bind y f) (bind n f)
 | .cond e y n => .cond e (bind y f) (bind n f)
@[simp] theorem eval_bind (x v) (q : Tree α β) (f : β → Tree α γ) :
 eval x v (bind q f) = (eval x v q).seq (fun b => eval x v (f b)) := by
 induction q <;> simp_all [bind,eval,Q.seq] <;> split <;> rfl
end Tree
end Window.Stream
end

-- Plans
section
/- Fixed, bounded iteration over arithmetic tableau tests. See LICENSE.openai. -/
namespace Window.Stream
inductive Plan : Type → Type 1 where
 | empty : Plan α
 | tree (q : Tree α Bool) : Plan α
 | cat (a b : Plan α) : Plan α
 | range (n : E α) (body : Plan (Option α)) : Plan α
 | guard (c : E α) (y n : Plan α) : Plan α
namespace Plan
def eval (x : List Bool) (v : α → Nat) : Plan α → List (Q Bool)
 | .empty => [] | .tree q => [q.eval x v] | .cat a b => eval x v a ++ eval x v b
 | .range n b => (List.range (n.val x v)).flatMap fun j => eval x (fun o => o.elim j v) b
 | .guard c y n => if c.val x v ≠ 0 then eval x v y else eval x v n
end Plan
end Window.Stream
end

-- Lower
section
/- Lower fixed tableau templates to bounded streams of triples. See LICENSE.openai. -/
namespace Window.Stream
namespace E
def rename (f : α → β) : E α → E β
 | .var a => .var (f a) | .const n => .const n | .len => .len | .read i => .read (rename f i)
 | .add a b => .add (rename f a) (rename f b) | .sub a b => .sub (rename f a) (rename f b) | .mul a b => .mul (rename f a) (rename f b) | .cond c y n => .cond (rename f c) (rename f y) (rename f n)
@[simp] theorem val_rename (x) (v : β → Nat) (f : α → β) (e : E α) : (e.rename f).val x v = e.val x (v ∘ f) := by induction e <;> simp_all [rename,val,Function.comp_def]
end E
abbrev EL (α : Type) := E α × Bool
abbrev ET (α : Type) := EL α × EL α × EL α
def EL.eval (x : List Bool) (v : α → Nat) (l : EL α) : L := (l.1.val x v,l.2)
def ET.eval (x : List Bool) (v : α → Nat) (t : ET α) : T := (EL.eval x v t.1,EL.eval x v t.2.1,EL.eval x v t.2.2)
inductive Script : Type → Type 1 where
 | empty : Script α
 | clause (t : ET (Option α)) : Script α
 | advance (n : E α) : Script α
 | cat (a b : Script α) : Script α
 | range (n : E α) (b : Script (Option α)) : Script α
 | guard (c : E α) (y n : Script α) : Script α
structure Fragment where
 size : Nat
 triples : Nat → List T
namespace Fragment
def nil : Fragment := ⟨0,fun _ => []⟩
def join (a b : Fragment) : Fragment := ⟨a.size+b.size, fun i => a.triples i ++ b.triples (i+a.size)⟩
end Fragment
namespace Script
def frag (x : List Bool) (v : α → Nat) : Script α → Fragment
 | .empty => .nil | .clause t => ⟨0,fun i => [ET.eval x (fun o => o.elim i v) t]⟩ | .advance n => ⟨n.val x v,fun _ => []⟩
 | .cat a b => (frag x v a).join (frag x v b)
 | .range n b => ((List.range (n.val x v)).map fun j => frag x (fun o => o.elim j v) b).foldr Fragment.join .nil
 | .guard c y n => if c.val x v ≠ 0 then frag x v y else frag x v n
end Script
namespace Tree
def sizeE : Tree α β → E α
 | .ret _ => .const 1 | .ask _ y n => .add (.const 1) (.add (sizeE y) (sizeE n)) | .cond c y n => .cond c (sizeE y) (sizeE n)
theorem sizeE_val (q : Tree α Bool) (x v) : q.sizeE.val x v = (nodes (q.eval x v)).length := by
 induction q <;> simp_all [sizeE,E.val,eval,nodes,Nat.add_comm,Nat.add_assoc] <;> split <;> rfl
private def g (i : E α) (b : Bool) : EL α := (.add (.mul (.const 2) i) (.const 1),b)
private def inE (i : E α) (b : Bool) : EL α := (.mul (.const 2) i,b)
def lower (base : E (Option α)) : Tree α Bool → Script α
 | .ret true => .empty | .ret false => .clause (g base false,g base false,g base false)
 | .cond c y n => .guard c (lower base y) (lower base n)
 | .ask c y n =>
   let l := E.add base (.const 1); let r := E.add l (y.sizeE.rename some); let j := c.rename some
   .cat (.clause (g base false,inE j false,g l true)) (.cat (.clause (g base false,inE j true,g r true)) (.cat (lower l y) (lower r n)))
private theorem lower_sz (q : Tree α Bool) (x v base) : ((lower base q).frag x v).size = 0 := by
 induction q generalizing base with
 | ret b => cases b <;> rfl
 | ask e y n iy ino => simp [lower,Script.frag,Fragment.join,iy,ino]
 | cond e y n iy ino => simp [lower,Script.frag]; split <;> simp_all
theorem lower_spec (q : Tree α Bool) (x v base i) : ((lower base q).frag x v).triples i = body (base.val x (fun o => o.elim i v)) (q.eval x v) := by
 induction q generalizing base i with
 | ret b => cases b <;> rfl
 | ask e y n iy ino => simp [lower,Script.frag,Fragment.join,lower_sz,iy,ino,ET.eval,EL.eval,g,inE,E.val,Tree.eval,body,gate,inp,sizeE_val,List.append_assoc,Function.comp_def]
 | cond e y n iy ino => simp [lower,Script.frag,eval]; split <;> simp_all

def emitTree (q : Tree α Bool) : Script α := let root := g (.var none : E (Option α)) true; .cat (.clause (root,root,root)) (.cat (lower (.var none) q) (.advance q.sizeE))
end Tree
def forestFrag (qs : List (Q Bool)) : Fragment := ⟨(qs.flatMap nodes).length, fun i => forest i qs⟩
theorem forest_append (as bs : List (Q Bool)) (i : Nat) : forest i (as++bs) = forest i as ++ forest (i+(as.flatMap nodes).length) bs := by
 induction as generalizing i <;> simp_all [forest,List.append_assoc,Nat.add_assoc]
theorem forest_join (as bs : List (Q Bool)) : (forestFrag as).join (forestFrag bs) = forestFrag (as++bs) := by
 unfold forestFrag Fragment.join; congr 1 <;> simp [forest_append]
theorem forest_fold (as : List (List (Q Bool))) : (as.map forestFrag).foldr Fragment.join .nil = forestFrag as.flatten := by induction as <;> simp_all [forest_join]; rfl
namespace Plan
def lower : Plan α → Script α
 | .empty => .empty | .tree q => q.emitTree | .cat a b => .cat (lower a) (lower b)
 | .range n b => .range n (lower b) | .guard c y n => .guard c (lower y) (lower n)
theorem lower_spec (p : Plan α) (x v) : (p.lower.frag x v) = forestFrag (p.eval x v) := by
 induction p with
 | empty => rfl
 | tree q => unfold lower Tree.emitTree; simp [Script.frag,Fragment.join,Tree.lower_sz,Tree.sizeE_val,Plan.eval,forestFrag,Tree.lower_spec,E.val,forest,unit,gate,ET.eval,EL.eval,Tree.g]
 | cat a b ia ib => simp [lower,Script.frag,ia,ib,forest_join,eval]
 | range n b ih => simp only [lower,Script.frag,eval,List.flatMap_def]; rw [← forest_fold]; simp [List.map_map,Function.comp_def,ih]
 | guard c y n iy ino => simp only [lower,Script.frag,eval]; split <;> simp_all
end Plan
end Window.Stream
end

-- ExprCode
section
/- Fixed register code for arithmetic expressions on tableau indices. See LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg
namespace E

def bump (d : Nat) : Nat → P Nat
 | 0 => .zero d | n+1 => .seq (bump d n) (.inc d)
theorem bump_exec (x) (s : S Nat) (d n) : (bump d n).exec x s = ⟨Function.update s.reg d n,s.words,s.work+1+s.reg d+n⟩ := by
 induction n with
 | zero => simp [bump,P.exec,S.put,Nat.add_assoc]
 | succ n ih => simp [bump,P.exec,S.put,ih,Function.update_idem,Nat.add_assoc]

inductive Op | add | sub | mul
def Op.eval : Op → Nat → Nat → Nat | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul
def Op.combine (op : Op) (d : Nat) : P Nat := match op with
 | .add => .seq (copyReg d (d+1)) (accumulate d (d+2))
 | .sub => .seq (copyReg d (d+1)) (minusReg d (d+2))
 | .mul => .seq (.zero d) (maddReg d (d+1) (d+2))
theorem combine_spec (op : Op) (d x) (s : S Nat) : let t := (op.combine d).exec x s
 t.reg = Function.update s.reg d (op.eval (s.reg (d+1)) (s.reg (d+2))) ∧ t.words = s.words := by
 cases op <;> simp [Op.combine,Op.eval,P.exec,copy_exec,accumulate_exec,minus_exec,madd_exec,Function.update_of_ne (show d+2 ≠ d by omega),Function.update_idem,S.put]

def code (ref : α → Nat) (d : Nat) : E α → P Nat
 | .var a => copyReg d (ref a) | .const n => bump d n | .len => .len d
 | .read i => .seq (code ref d i) (.read d d)
 | .add a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (Op.add.combine d))
 | .sub a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (Op.sub.combine d))
 | .mul a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (Op.mul.combine d))
 | .cond c y n => .seq (code ref d c) (.branch d (code ref d y) (code ref d n))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (e : E α) (s t : S Nat) := t.reg d = e.val x (s.reg ∘ ref) ∧ (∀ j < d, t.reg j = s.reg j) ∧ t.words = s.words
private theorem envEq {ref : α → Nat} {s t : S Nat} {d : Nat} (hr : ∀ a, ref a < d) (hf : ∀ j < d, t.reg j = s.reg j) : t.reg ∘ ref = s.reg ∘ ref := funext fun a => hf _ (hr a)
private theorem two {x : List Bool} {ref : α → Nat} {d} {a b : E α} {s t u : S Nat} (op : Op)
 (hr : ∀ j, ref j < d) (ha : At x ref (d+1) a s t) (hb : At x ref (d+2) b t u) :
 let v := (op.combine d).exec x u
 v.reg d = op.eval (a.val x (s.reg ∘ ref)) (b.val x (s.reg ∘ ref)) ∧ (∀ j < d, v.reg j = s.reg j) ∧ v.words = s.words := by
 obtain ⟨h,w⟩ := combine_spec op d x u
 simp only [h,w,Function.update_self,hb.2.2,ha.2.2,and_true,hb.2.1 (d+1) (by omega),ha.1,hb.1,envEq (d:=d+1) (fun a => Nat.lt_succ_of_lt (hr a)) ha.2.1,true_and]
 intro j hj; rw [Function.update_of_ne (by omega : j ≠ d),hb.2.1 _ (by omega),ha.2.1 _ (by omega)]

theorem code_spec (e : E α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d e s ((code ref d e).exec x s) := by
 induction e generalizing d s with
 | var a => simp [At,code,copy_exec x s (Nat.ne_of_lt (hr a)),val,Function.comp_def]; intro j h; exact Function.update_of_ne (by omega) ..
 | const n => simp [At,code,bump_exec,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | len => simp [At,code,P.exec,S.put,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | read i ih =>
   obtain ⟨he,hf,hw⟩ := ih d hr s; simp [At,code,P.exec,S.put,val,he,hw]; intro j h; rw [Function.update_of_ne (by omega : j ≠ d),hf _ h]
 | add a b ia ib | sub a b ia ib | mul a b ia ib =>
   first | apply two Op.add hr | apply two Op.sub hr | apply two Op.mul hr
   all_goals first | apply ia | apply ib
   all_goals intro j; specialize hr j; omega
 | cond c y n ic iy ineg =>
   let t := (code ref d c).exec x s
   obtain ⟨he,hf,hw⟩ : At x ref d c s t := ic d hr s
   have hy := iy d hr (t.tick 1); have hn := ineg d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   split <;> rename_i h
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hy.1 (And.intro (fun j hj => (hy.2.1 j hj).trans (hf j hj)) (hy.2.2.trans hw)))
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hn.1 (And.intro (fun j hj => (hn.2.1 j hj).trans (hf j hj)) (hn.2.2.trans hw)))
end E
end Window.Stream
end

-- ScriptCode
section
/- Structured bounded streams compiled to fixed register programs. See LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg
namespace Script
abbrev ports : Ports Nat := ⟨1,2,3,4⟩
def skip : P Nat := .repeatN 3 (.inc 3)
def code (phase : Pass) (ref : α → Nat) (d : Nat) : Script α → P Nat
 | .empty => skip
 | .advance n => .seq (n.code ref d) (accumulate 0 d)
 | .clause t =>
   let ρ := fun (o : Option α) => o.elim 0 ref
   .seq (t.1.1.code ρ d) (.seq (t.2.1.1.code ρ (d+1)) (.seq (t.2.2.1.code ρ (d+2)) (regClause ports phase (d,t.1.2) (d+1,t.2.1.2) (d+2,t.2.2.2))))
 | .cat a b => .seq (code phase ref d a) (code phase ref d b)
 | .guard c y n => .seq (c.code ref d) (.branch d (code phase ref d y) (code phase ref d n))
 | .range n b => .seq (n.code ref d) (.seq (.zero (d+1)) (.repeatN d (.seq (code phase (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))))
structure Obs where
 cursor : Nat
 sum : Nat
 count : Nat
 words : List Nat
 deriving DecidableEq
def obs (s : S Nat) : Obs := ⟨s.reg 0,s.reg 1,s.reg 2,s.words⟩
def Obs.act (phase : Pass) (f : Fragment) (o : Obs) : Obs :=
 let ts := f.triples o.cursor
 match phase with
 | .header => ⟨o.cursor+f.size,o.sum+(ts.map span).sum,o.count+ts.length,o.words⟩
 | .data => ⟨o.cursor+f.size,o.sum,o.count,o.words++ts.flatMap Window.Stream.words⟩
@[simp] theorem act_nil (phase o) : Obs.act phase .nil o = o := by cases phase <;> cases o <;> simp [Obs.act,Fragment.nil]
theorem act_join (phase a b o) : Obs.act phase (a.join b) o = Obs.act phase b (Obs.act phase a o) := by cases phase <;> simp [Obs.act,Fragment.join,Nat.add_assoc,List.append_assoc]
def Spec (phase : Pass) (d : Nat) (f : Fragment) (s t : S Nat) := obs t = Obs.act phase f (obs s) ∧ ∀ j, 3 ≤ j → j < d → t.reg j = s.reg j
private theorem ex_obs {x ref d} {e : E α} {s t} (h : E.At x ref d e s t) (hd : 5 ≤ d) : obs t = obs s := by simp [obs,h.2.1 0 (by omega),h.2.1 1 (by omega),h.2.1 2 (by omega),h.2.2]
private theorem ex_env {x ref d} {e : E α} {s t} (h : E.At x ref d e s t) {ρ : β → Nat} (hr : ∀ a, ρ a < d) : t.reg ∘ ρ = s.reg ∘ ρ := funext fun a => h.2.1 _ (hr a)
private theorem skip_spec (x d phase) (s : S Nat) (hz : s.reg 3 = 0) : Spec phase d .nil s (skip.exec x s) := by simp [Spec,skip,P.exec,hz,obs,S.tick]
private theorem advance_spec (x ref d phase) (n : E α) (s : S Nat) (hd : 5 ≤ d) (hr : ∀ a, ref a < d) : Spec phase d ((advance n).frag x (s.reg ∘ ref)) s ((code phase ref d (.advance n)).exec x s) := by
 let t := (n.code ref d).exec x s; have h : E.At x ref d n s t := E.code_spec _ _ _ _ hr _
 change Spec _ _ _ s ((accumulate 0 d).exec x t)
 rw [accumulate_exec]; cases phase <;> simp [Spec,obs,Obs.act,frag,h.1,h.2.1 0 (by omega),h.2.1 1 (by omega),h.2.1 2 (by omega),h.2.2] <;> intros j hj hj' <;> rw [Function.update_of_ne (by omega : j ≠ 0),h.2.1 j hj']
private theorem clause_spec (x ref d phase) (q : ET (Option α)) (s : S Nat) (hd : 5 ≤ d) (hr : ∀ a, ref a < d) (hz : s.reg 3 = 0) (ho : s.reg 4 = 1) : Spec phase d ((clause q).frag x (s.reg ∘ ref)) s ((code phase ref d (.clause q)).exec x s) := by
 let ρ := fun o : Option α => o.elim 0 ref
 have hρ (o) : ρ o < d := by cases o <;> simp [ρ,hr] <;> omega
 let a := (q.1.1.code ρ d).exec x s
 let b := (q.2.1.1.code ρ (d+1)).exec x a
 let c := (q.2.2.1.code ρ (d+2)).exec x b
 have ha : E.At x ρ d q.1.1 s a := E.code_spec _ _ _ _ hρ _
 have hb : E.At x ρ (d+1) q.2.1.1 a b := E.code_spec _ _ _ _ (fun j => by specialize hρ j; omega) _
 have hc : E.At x ρ (d+2) q.2.2.1 b c := E.code_spec _ _ _ _ (fun j => by specialize hρ j; omega) _
 have frame (j) (hj : j < d) : c.reg j = s.reg j := (hc.2.1 j (by omega)).trans ((hb.2.1 j (by omega)).trans (ha.2.1 j hj))
 have ew : c.words = s.words := hc.2.2.trans (hb.2.2.trans ha.2.2)
 let u := (d,q.1.2); let v := (d+1,q.2.1.2); let w := (d+2,q.2.2.2)
 have ee : (evalReg c u,evalReg c v,evalReg c w) = ET.eval x (fun o => o.elim (s.reg 0) (s.reg ∘ ref)) q := by
   have hev : s.reg ∘ ρ = (fun o => o.elim (s.reg 0) (s.reg ∘ ref)) := funext fun o => by cases o <;> rfl
   simp [ET.eval,EL.eval,evalReg,u,v,w,hc.2.1 d (by omega),hc.2.1 (d+1) (by omega),hb.2.1 d (by omega),ha.1,hb.1,hc.1,ex_env hb (fun j => Nat.lt_succ_of_lt (hρ j)),ex_env ha hρ,hev]
 change Spec _ _ _ s ((regClause ports phase u v w).exec x c)
 cases phase with
 | header =>
   obtain ⟨h,e,_⟩ := regClause_header x c ports u v w (by decide) (by dsimp [ports,v]; omega) (by dsimp [ports,w]; omega)
   simp [Spec,obs,Obs.act,frag,h,e,ew,ee,ports,frame 0 (by omega),frame 1 (by omega),frame 2 (by omega)]; intro j hj hj'; rw [Function.update_of_ne (by omega : j ≠ 2),Function.update_of_ne (by omega : j ≠ 1),frame j hj']
 | data =>
   obtain ⟨h,e,_⟩ := regClause_data x c ports ((frame 3 (by omega)).trans hz) ((frame 4 (by omega)).trans ho) u v w
   simp [Spec,obs,Obs.act,frag,h,e,ew,ee,frame 0 (by omega),frame 1 (by omega),frame 2 (by omega)]; exact fun j _ => frame j

private theorem fold_act (fs : List Fragment) (phase o) : Obs.act phase (fs.foldr Fragment.join .nil) o = fs.foldl (fun a f => Obs.act phase f a) o := by induction fs generalizing o <;> simp_all [act_join]
private abbrev Valid (s : S Nat) := s.reg 3 = 0 ∧ s.reg 4 = 1
private theorem carry {phase d f s t} (h : Spec phase d f s t) (hd : 5 ≤ d) (valid : Valid s) : Valid t := ⟨(h.2 3 (by decide) (by omega)).trans valid.1,(h.2 4 (by decide) (by omega)).trans valid.2⟩
private theorem carryEnv {phase d f s t} (h : Spec phase d f s t) {ref : α → Nat} (lo : ∀ a, 3 ≤ ref a) (hi : ∀ a, ref a < d) : t.reg ∘ ref = s.reg ∘ ref := funext fun a => h.2 _ (lo a) (hi a)
private abbrev Correct (p : Script α) (phase : Pass) (x : List Bool) := ∀ (ref : α → Nat) (d : Nat) (s : S Nat), 5 ≤ d → (∀ a, 3 ≤ ref a) → (∀ a, ref a < d) → Valid s → Spec phase d (p.frag x (s.reg ∘ ref)) s ((p.code phase ref d).exec x s)
private theorem range_spec (b : Script (Option α)) (n : E α) (phase x) (ih : Correct b phase x) : Correct (.range n b) phase x := by
 intro ref d s hd lo hi valid
 let t := (n.code ref d).exec x s
 have he : E.At x ref d n s t := E.code_spec _ _ _ _ hi _
 let u := t.put (d+1) 0 (1+t.reg (d+1)); let start := u.tick (1+u.reg d)
 let ρ := fun o : Option α => o.elim (d+1) ref
 have hlo (o) : 3 ≤ ρ o := by cases o <;> simp [ρ,lo] <;> omega
 have hhi (o) : ρ o < d+2 := by cases o <;> simp [ρ] <;> first | omega | exact Nat.lt_trans (hi _) (by omega)
 let step := fun z : S Nat => (((P.seq (b.code phase ρ (d+2)) (.inc (d+1))).exec x z).tick 1)
 let fs := fun j => b.frag x (fun o => o.elim j (s.reg ∘ ref))
 have initFrame (j) (hj : j<d) : start.reg j = s.reg j := by simp [start,u,S.put,S.tick,Function.update_of_ne (by omega : j ≠ d+1),he.2.1 _ hj]
 have inv (k) : let z := step^[k] start
     obs z = ((List.range k).map fs).foldl (fun o f => Obs.act phase f o) (obs s) ∧ z.reg (d+1) = k ∧ ∀ j, 3 ≤ j → j < d → z.reg j = s.reg j := by
   induction k with
   | zero => simp [obs,initFrame 0 (by omega),initFrame 1 (by omega),initFrame 2 (by omega)]; exact ⟨by simp [start,u,S.tick,S.put,he.2.2],by simp [start,u,S.tick,S.put],fun j _ => initFrame j⟩
   | succ k ik =>
     let z := step^[k] start
     obtain ⟨oz,iz,fz⟩ := ik
     have ve : z.reg ∘ ρ = (fun o => o.elim k (s.reg ∘ ref)) := by funext o; cases o with | none => exact iz | some a => exact fz _ (lo a) (hi a)
     let v := (b.code phase ρ (d+2)).exec x z
     have hv : Spec phase (d+2) (fs k) z v := by rw [show fs k = b.frag x (z.reg ∘ ρ) by rw [ve]]; exact ih _ _ _ (by omega) hlo hhi ⟨(fz 3 (by decide) (by omega)).trans valid.1,(fz 4 (by decide) (by omega)).trans valid.2⟩
     have idx := (hv.2 (d+1) (by omega) (by omega)).trans iz
     rw [Function.iterate_succ_apply']; change obs ((v.put (d+1) (v.reg (d+1)+1) 1).tick 1) = _ ∧ _
     have sameObs : obs ((v.put (d+1) (v.reg (d+1)+1) 1).tick 1) = obs v := by simp [obs,S.put,S.tick,Function.update_of_ne (by omega : 0 ≠ d+1),Function.update_of_ne (by omega : 1 ≠ d+1),Function.update_of_ne (by omega : 2 ≠ d+1)]
     rw [sameObs,hv.1]; simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,← oz]; refine ⟨rfl,?_,?_⟩
     · change (Function.update v.reg (d+1) (v.reg (d+1)+1)) (d+1) = _; simp [idx]
     · intro j hj hj'; change (Function.update v.reg (d+1) _) j = _; rw [Function.update_of_ne (by omega : j ≠ d+1),hv.2 _ hj (by omega),fz _ hj hj']
 have cnt : u.reg d = n.val x (s.reg ∘ ref) := by simp [u,S.put,he.1]
 obtain ⟨a,_,c⟩ := inv (u.reg d)
 change obs (step^[u.reg d] start) = Obs.act phase _ _ ∧ _
 refine ⟨?_,c⟩; change _ = Obs.act phase (((List.range _).map fs).foldr Fragment.join .nil) _; rw [fold_act,← cnt]; exact a

theorem code_spec (p : Script α) (phase x) : Correct p phase x := by
 induction p with
 | empty => intro ref d s _ _ _ h; exact skip_spec _ _ _ _ h.1
 | advance n => intro ref d s hd lo hi _; exact advance_spec _ _ _ _ _ _ hd hi
 | clause q => intro ref d s hd lo hi h; exact clause_spec _ _ _ _ _ _ hd hi h.1 h.2
 | range n b ih => exact range_spec b n phase x ih
 | cat a b ia ib =>
   intro ref d s hd lo hi v; let t := (a.code phase ref d).exec x s
   have h := ia ref d s hd lo hi v; have g := ib ref d t hd lo hi (carry h hd v)
   have ev : t.reg ∘ ref = s.reg ∘ ref := carryEnv h lo hi
   rw [ev] at g; exact ⟨g.1.trans (by rw [frag,act_join,← h.1]),fun j hj hj' => (g.2 _ hj hj').trans (h.2 _ hj hj')⟩
 | guard c y n iy ino =>
   intro ref d s hd lo hi v; let t := (c.code ref d).exec x s; let u := t.tick 1
   have h : E.At x ref d c s t := E.code_spec _ _ _ _ hi _
   have env : u.reg ∘ ref = s.reg ∘ ref := ex_env h hi
   have eqo : obs u = obs s := ex_obs h hd
   have good : Valid u := ⟨(h.2.1 3 (by omega)).trans v.1,(h.2.1 4 (by omega)).trans v.2⟩
   change Spec _ _ (if _ then _ else _) _ (if t.reg d ≠ 0 then _ else _); rw [h.1]; split
   · have g := iy ref d u hd lo hi good; rw [env] at g; exact ⟨g.1.trans (by rw [eqo]),fun j hj hj' => (g.2 _ hj hj').trans (h.2.1 _ hj')⟩
   · have g := ino ref d u hd lo hi good; rw [env] at g; exact ⟨g.1.trans (by rw [eqo]),fun j hj hj' => (g.2 _ hj hj').trans (h.2.1 _ hj')⟩
end Script
end Window.Stream
end

-- PlanProgram
section
/- Two-pass emission: count and sum indices, emit the header, then replay clauses. -/
namespace Window.Stream
open Compact.Reg OAI.BinPackingGames.Foundations.Complexity
namespace Plan
abbrev noRef : Empty → Nat := Empty.elim
def program (p : Plan Empty) : P Nat := .seq (.inc 4) (.seq (p.lower.code .header noRef 5) (.seq (.inc 1) (.seq (.emit 1) (.seq (.emit 2) (.seq (.zero 0) (p.lower.code .data noRef 5))))))
def packed (p : Plan Empty) (x : List Bool) := pack (forest 0 (p.eval x noRef))
theorem program_words (p : Plan Empty) (x) : (p.program.exec x S.init).words = formulaWords (p.packed x) := by
 let a := (P.inc 4 : P Nat).exec x S.init; let b := (p.lower.code .header noRef 5).exec x a
 let c := ((P.seq (.inc 1) (.seq (.emit 1) (.seq (.emit 2) (.zero 0)))) : P Nat).exec x b
 let qs := p.eval x noRef; let ts := forest 0 qs
 have ve (t : S Nat) : t.reg ∘ noRef = noRef := funext fun a => nomatch a
 have ah := Script.code_spec p.lower .header x noRef 5 a (by decide) (fun a => nomatch a) (fun a => nomatch a) (by exact ⟨rfl,rfl⟩)
 obtain ⟨ah,af⟩ := ah; rw [ve,lower_spec] at ah
 have bobs : Script.obs b = ⟨(qs.flatMap nodes).length,(ts.map span).sum,ts.length,[]⟩ := by simpa [b,a,Script.Obs.act,forestFrag,Script.obs,P.exec,S.put,S.init,ts,qs] using ah
 have h1 : b.reg 1 = (ts.map span).sum := congrArg Script.Obs.sum bobs
 have h2 : b.reg 2 = ts.length := congrArg Script.Obs.count bobs
 have hw : b.words = [] := congrArg Script.Obs.words bobs
 have hz : b.reg 3 = 0 := af 3 (by decide) (by decide)
 have ho : b.reg 4 = 1 := af 4 (by decide) (by decide)
 have dh := Script.code_spec p.lower .data x noRef 5 c (by decide) (fun a => nomatch a) (fun a => nomatch a) (by exact ⟨by simpa [c,P.exec,S.put] using hz,by simpa [c,P.exec,S.put] using ho⟩)
 obtain ⟨dh,_⟩ := dh; rw [ve,lower_spec] at dh
 have wh := congrArg Script.Obs.words dh
 change ((p.lower.code .data noRef 5).exec x c).words = _
 rw [packed,pack_words]; simpa [Script.Obs.act,forestFrag,Script.obs,c,P.exec,S.put,h1,h2,hw,ts,qs] using wh
end Plan
end Window.Stream
end

-- Budget
section
/- Polynomial envelopes for bounded iteration; tiers separate indices, cursor, and scratch. -/
namespace Window.Stream.Resources
open Compact.Reg
abbrev Poly := Polynomial Nat
abbrev ev (p : Poly) (n : Nat) := p.eval n
theorem mono (p : Poly) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
 induction p using Polynomial.induction_on' with
 | add _ _ ha hb => simpa using Nat.add_le_add ha hb
 | monomial n c => simp only [Polynomial.eval_monomial]; gcongr
structure Inp (x : List Bool) (ref : α → Nat) (s : S Nat) (a b m : Nat) : Prop where
 len : x.length ≤ a
 env : ∀ j, s.reg (ref j) ≤ a
 cursor : s.reg 0 ≤ b
 regs : ∀ j, s.reg j ≤ m
 ab : a ≤ b
 bm : b ≤ m
structure Out (p : Poly) (a b m : Nat) (s t : S Nat) : Prop where
 cursor : t.reg 0 ≤ b+p.eval a
 regs : ∀ j, t.reg j ≤ m+p.eval b
 work : t.work ≤ s.work+p.eval m

noncomputable def mix (p q : Poly) : Poly := p + q.comp (Polynomial.X+p)
theorem chain {p q a b m : _} {s t u : S Nat} (ab : a ≤ b) (bm : b ≤ m) (h : Out p a b m s t) (g : Out q a (b+p.eval a) (m+p.eval b) t u) : Out (mix p q) a b m s u := by
 constructor
 · have := g.cursor; simp [mix]; have := mono q (Nat.le_add_right a (p.eval a)); omega
 · intro j; have hj := g.regs j; have hz := mono q (Nat.add_le_add_left (mono p ab) b); simp [mix]; omega
 · have hw := g.work; have hz := mono q (Nat.add_le_add_left (mono p bm) m); have := h.work; simp [mix]; omega
abbrev Valid (s : S Nat) := s.reg 3 = 0 ∧ s.reg 4 = 1
abbrev Scope (ref : α → Nat) (d : Nat) := 5 ≤ d ∧ ∀ j, 3 ≤ ref j ∧ ref j < d
abbrev Limit (s : Script α) (p : Poly) := ∀ phase x ref d z a b m, Scope ref d → Valid z → Inp x ref z a b m → Out p a b m z ((s.code phase ref d).exec x z)
theorem scopeFrame (s : Script α) (phase x ref d z) (hd : Scope ref d) (h : Valid z) : let t := (s.code phase ref d).exec x z; Valid t ∧ ∀ j, t.reg (ref j) = z.reg (ref j) := by
 have g := (Script.code_spec s phase x ref d z hd.1 (fun j => (hd.2 j).1) (fun j => (hd.2 j).2) h).2
 exact ⟨⟨(g 3 (by decide) (by have := hd.1; omega)).trans h.1,(g 4 (by decide) (by have := hd.1; omega)).trans h.2⟩,fun j => g _ (hd.2 j).1 (hd.2 j).2⟩
theorem cat {s t : Script α} {p q} (hp : Limit s p) (hq : Limit t q) : Limit (.cat s t) (mix p q) := by
 intro phase x ref d z a b m hd v h
 have g := hp phase x ref d z a b m hd v h
 obtain ⟨vv,fr⟩ := scopeFrame s phase x ref d z hd v
 apply chain h.ab h.bm g (hq phase x ref d _ _ _ _ hd vv ?_)
 exact ⟨h.len,fun j => (fr j).le.trans (h.env j),g.cursor,g.regs,by have := h.ab; omega,Nat.add_le_add h.bm (mono p h.ab)⟩
end Window.Stream.Resources
end

-- ExprLimit
section
/- Interface for expression resource accounting. -/
namespace Window.Stream.Resources
open Compact.Reg
abbrev ELimit (e : E α) (p : Poly) := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a → (∀ j, s.reg (ref j) ≤ a) → a ≤ m → (∀ j, s.reg j ≤ m) → let t := (e.code ref d).exec x s; t.reg d ≤ p.eval a ∧ (∀ j, t.reg j ≤ m+p.eval a) ∧ t.work ≤ s.work+p.eval m
end Window.Stream.Resources
end

-- RangeLimit
section
/- Accounting for snapshot iteration in nested tableau streams. -/
namespace Window.Stream.Resources
open Compact.Reg Polynomial
noncomputable section
private def arg (p : Poly) := X+p+1
private def cur (p q : Poly) := arg p + p * q.comp (arg p)
private def mem (p q : Poly) := X + cur p q + p + p * (q.comp (X + cur p q)+1)
private def tim (p q : Poly) := 4 + 2*X + 4*p + p * (q.comp (mem p q)+2)
private def total (p q : Poly) := cur p q + mem p q + tim p q
private theorem loop_bound (p q : Poly) (a b m n : Nat) (s : S Nat) (z : Nat → S Nat) (ab : a ≤ b) (bm : b ≤ m) (hn : n ≤ p.eval a)
 (ic : (z 0).reg 0 ≤ b) (ir : ∀ j, (z 0).reg j ≤ m+p.eval a) (iw : (z 0).work ≤ s.work+4+2*m+4*p.eval m)
 (step : ∀ k < n, ∀ B M, (arg p).eval a ≤ B → B ≤ M → (z k).reg 0 ≤ B → (∀ j, (z k).reg j ≤ M) →
 (z (k+1)).reg 0 ≤ B+q.eval ((arg p).eval a) ∧ (∀ j,(z (k+1)).reg j ≤ M+q.eval B+1) ∧ (z (k+1)).work ≤ (z k).work+q.eval M+2) : Out (total p q) a b m s (z n) := by
 let A := (arg p).eval a
 let B := fun k => b+A+k*q.eval A
 let M := fun k => m+(cur p q).eval b+p.eval a+k*(q.eval (b+(cur p q).eval b)+1)
 have cb k (hk : k ≤ n) : B k ≤ b+(cur p q).eval b := by
   have hA := mono (arg p) ab; have hq := mono q hA; have hk' := hk.trans (hn.trans (mono p ab)); dsimp [B,A]; simp only [cur,eval_add,eval_mul,eval_comp]; have := Nat.mul_le_mul hk' hq; omega
 have ub k (hk : k ≤ n) : M k ≤ (mem p q).eval m := by
   have hh : b+(cur p q).eval b ≤ m+(cur p q).eval m := Nat.add_le_add bm (mono _ bm)
   have hp := mono p (ab.trans bm); have hk' := hk.trans (hn.trans hp); dsimp [M]; simp only [mem,eval_add,eval_X,eval_mul,eval_comp,eval_one]; gcongr <;> first | apply mono; assumption | assumption
 have inv k (hk : k ≤ n) : (z k).reg 0 ≤ B k ∧ (∀ j,(z k).reg j ≤ M k) ∧ (z k).work ≤ s.work+4+2*m+4*p.eval m+k*(q.eval ((mem p q).eval m)+2) := by
   induction k with
   | zero => simp [B,M]; exact ⟨by omega,fun j => by have := ir j; omega,iw⟩
   | succ k ih =>
     obtain ⟨hc,hr,hw⟩ := ih (by omega)
     have hb := cb k (by omega); have hm := ub k (by omega)
     have hbm : B k ≤ M k := by dsimp [M]; omega
     obtain ⟨oc,orr,ow⟩ := step k (by omega) (B k) (M k) (by dsimp [B,A]; omega) hbm hc hr
     have hq := mono q hb; have hq' := mono q hm
     constructor
     · simpa [B,Nat.succ_mul,Nat.add_assoc] using oc
     · constructor
       · intro j; have := orr j; dsimp [M] at *; rw [Nat.succ_mul]; omega
       · simp only [Nat.succ_mul]; omega
 obtain ⟨oc,orr,ow⟩ := inv n le_rfl
 constructor
 · have hmul := Nat.mul_le_mul_right (q.eval A) hn; dsimp [B] at oc; simp only [total,cur,eval_add,eval_mul,eval_comp]; dsimp [A] at *; omega
 · intro j; have hj := (orr j).trans (ub n le_rfl); -- use b-tier growth, not the coarser m-tier bound
   have ha := mono p ab; have hn' := hn.trans ha
   have mul := Nat.mul_le_mul_right (q.eval (b+(cur p q).eval b)+1) hn'
   have hv := orr j; dsimp [M] at hv; simp only [total,mem,eval_add,eval_X,eval_mul,eval_comp,eval_one]; omega
 · have hn' := hn.trans (mono p (ab.trans bm)); have mul := Nat.mul_le_mul_right (q.eval ((mem p q).eval m)+2) hn'
   simp only [total,tim,eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]; omega

theorem range {e : E α} {bdy : Script (Option α)} {p q : Poly} (he : ELimit e p) (hh : Limit bdy q) : ∃ r, Limit (.range e bdy) r := by
 refine ⟨total p q,?_⟩; intro phase x ref d s a b m hd valid h
 let t := (e.code ref d).exec x s; let u := t.put (d+1) 0 (1+t.reg (d+1)); let start := u.tick (1+u.reg d)
 let n := u.reg d; let ρ := fun o : Option α => o.elim (d+1) ref
 let step := fun z : S Nat => (((P.seq (bdy.code phase ρ (d+2)) (.inc (d+1))).exec x z).tick 1)
 let z := fun k : Nat => step^[k] start
 have D := hd.1; have H (j) := (hd.2 j).2
 have rs : Scope ρ (d+2) := ⟨by omega,fun o => by cases o with | none => dsimp [ρ]; omega | some j => exact ⟨(hd.2 j).1,by dsimp [ρ]; specialize H j; omega⟩⟩
 have hm := h.ab.trans h.bm
 obtain ⟨en,er,ew⟩ := he x ref d s a m H h.len h.env hm h.regs
 have hn : n ≤ p.eval a := by simpa [n,u,t,S.put] using en
 have ef := (E.code_spec e x ref d H s).2.1
 have initF (j) (hj : j < d) : start.reg j = s.reg j := by simp [start,u,S.tick,S.put,Function.update_of_ne (by omega : j ≠ d+1),t,ef _ hj]
 have frame (k) : (z k).reg (d+1) = k ∧ Valid (z k) ∧ ∀ j, (z k).reg (ref j) = s.reg (ref j) := by
   induction k with
   | zero => exact ⟨by simp [z,start,u,S.tick,S.put],⟨(initF 3 (by omega)).trans valid.1,(initF 4 (by omega)).trans valid.2⟩,fun j => initF _ (H j)⟩
   | succ k ih =>
     obtain ⟨vv,fr⟩ := scopeFrame bdy phase x ρ (d+2) (z k) rs ih.2.1
     have idx := (fr none).trans ih.1
     change _ = _ ∧ _; simp only [z,Function.iterate_succ_apply']; change (Function.update _ (d+1) (_+1)) (d+1) = _ ∧ _
     refine ⟨by simpa [ρ] using idx,⟨?_,?_⟩,fun j => ?_⟩
     · exact (Function.update_of_ne (by omega : 3 ≠ d+1) ..).trans vv.1
     · exact (Function.update_of_ne (by omega : 4 ≠ d+1) ..).trans vv.2
     · exact (Function.update_of_ne (by specialize H j; omega : ref j ≠ d+1) ..).trans ((fr (some j)).trans (ih.2.2 j))
 change Out _ _ _ _ _ (z n)
 apply loop_bound p q a b m n s z h.ab h.bm hn ((initF 0 (by omega)).le.trans h.cursor)
 · intro j; by_cases eq : j = d+1
   · subst j; simp [z,start,u,S.tick,S.put]
   · simpa [z,start,u,S.tick,S.put,Function.update_of_ne eq,t] using er j
 · have ed := er (d+1); have en' := mono p hm
   change t.work + (1+t.reg (d+1)) + (1+n) ≤ _; change t.work ≤ _ at ew; change t.reg (d+1) ≤ _ at ed; omega
 · intro k hk B M hB hM hc hr
   have fa := frame k
   have input : Inp x ρ (z k) ((arg p).eval a) B M := by
     refine ⟨?_,?_,hc,hr,hB,hM⟩
     · simp [arg]; have := h.len; omega
     · intro o; cases o with
       | none => simp [ρ,fa.1,arg]; omega
       | some j => simp [ρ,fa.2.2,arg]; have := h.env j; omega
   let v := (bdy.code phase ρ (d+2)).exec x (z k)
   obtain ⟨oc,orr,ow⟩ := hh phase x ρ (d+2) (z k) _ B M rs fa.2.1 input
   have e0 : z (k+1) = (v.put (d+1) (v.reg (d+1)+1) 1).tick 1 := by simp [z,v,step,Function.iterate_succ_apply',P.exec]
   rw [e0]; refine ⟨by simpa [S.tick,S.put,v] using oc,?_,by dsimp [S.tick,S.put]; dsimp [v]; omega⟩
   intro j; by_cases eq : j = d+1
   · subst j; simpa [S.tick,S.put,v] using Nat.add_le_add_right (orr (d+1)) 1
   · dsimp [S.tick,S.put]; rw [Function.update_of_ne eq]; exact (orr j).trans (by omega)
end
end Window.Stream.Resources
end

-- AtomLimit
section
/- Atomic resource bounds for the two-pass tableau emitter. -/
namespace Window.Stream.Resources
open Compact.Reg Polynomial
noncomputable section
abbrev AllE := ∀ {α : Type} (e : E α), ∃ p, ELimit e p
private theorem weakenE {e : E α} {p q : Poly} (hp : ELimit e p) (g : ∀ n, p.eval n ≤ q.eval n) : ELimit e q := by
 intro x ref d s a m hd hl hv ham hr; obtain ⟨o,r,w⟩ := hp x ref d s a m hd hl hv ham hr; exact ⟨o.trans (g a),fun j => (r j).trans (Nat.add_le_add_left (g a) _),w.trans (Nat.add_le_add_left (g m) _)⟩
theorem empty : Limit (.empty : Script α) 1 := by
 intro phase x ref d z a b m hd v h; have hz := v.1; constructor <;> simp [Script.code,Script.skip,P.exec,hz,S.tick] <;> first | exact Nat.le_succ_of_le h.cursor | intro j; exact Nat.le_succ_of_le (h.regs j)
theorem advance (e : E α) {p} (g : ELimit e p) : Limit (.advance e) (1+4*p) := by
 intro phase x ref d s a b m hd v h; let t := (e.code ref d).exec x s
 have H (j) := (hd.2 j).2
 obtain ⟨o,r,w⟩ := g x ref d s a m H h.len h.env (h.ab.trans h.bm) h.regs
 have D := hd.1; have F : t.reg 0 = s.reg 0 := (E.code_spec e x ref d H s).2.1 _ (by omega)
 have pab := mono p h.ab; have pbm := mono p h.bm; have oc := h.cursor; have bm := h.bm
 change Out _ _ _ _ s ((accumulate 0 d).exec x t); rw [accumulate_exec]; change t.reg d ≤ _ at o; change t.work ≤ _ at w
 constructor
 · simp [F]; omega
 · intro j; by_cases hj : j=0
   · subst j; simp [F]; omega
   · simp [Function.update_of_ne hj]; have := r j; change t.reg j ≤ _ at this; omega
 · simp; omega

theorem guard {e : E α} {y n : Script α} {p q r : Poly} (ep : ELimit e p) (yq : Limit y q) (nr : Limit n r) : Limit (.guard e y n) (1+p+(q+r).comp (X+p)) := by
 intro phase x ref d s a b m hd v h; let t := (e.code ref d).exec x s; let u := t.tick 1
 have D := hd.1; have H j := (hd.2 j).2
 have F := (E.code_spec e x ref d H s).2.1
 obtain ⟨_,rs,ws⟩ := ep x ref d s a m H h.len h.env (h.ab.trans h.bm) h.regs
 have vn : Valid u := ⟨(F 3 (by omega)).trans v.1,(F 4 (by omega)).trans v.2⟩
 have h' : Inp x ref u a b (m+p.eval a) := ⟨h.len,fun j => (F _ (H j)).le.trans (h.env j),(F 0 (by omega)).le.trans h.cursor,rs,h.ab,h.bm.trans (Nat.le_add_right ..)⟩
 change Out _ _ _ _ s (if t.reg d ≠ 0 then _ else _)
 have pab := mono p h.ab; have pam := mono p (h.ab.trans h.bm)
 have lift (pp : Poly) (w : S Nat) (le : ∀ i, pp.eval i ≤ (q+r).eval i) (z : Out pp a b (m+p.eval a) u w) : Out (1+p+(q+r).comp (X+p)) a b m s w := by
   constructor
   · have hh := (le a).trans (mono (q+r) (Nat.le_add_right a (p.eval a))); have hc := z.cursor; simp at hh ⊢; omega
   · intro j; have hh := (le b).trans (mono (q+r) (Nat.le_add_right b (p.eval b))); have hr := z.regs j; simp at hh ⊢; omega
   · have hh := (le _).trans (mono (q+r) (Nat.add_le_add_left pam m)); have hw := z.work; change t.work ≤ _ at ws; change _ ≤ t.work+1+_ at hw; simp at hh ⊢; omega
 split
 · exact lift q _ (by simp) (yq phase x ref d u a b _ hd vn h')
 · exact lift r _ (by simp) (nr phase x ref d u a b _ hd vn h')

theorem clause (allE : AllE) (t : ET (Option α)) : ∃ f, Limit (.clause t) f := by
 obtain ⟨p1,h1⟩ := allE t.1.1; obtain ⟨p2,h2⟩ := allE t.2.1.1; obtain ⟨p3,h3⟩ := allE t.2.2.1
 let p := p1+p2+p3
 replace h1 := weakenE (q:=p) h1 (by intro n; simp [p] <;> omega)
 replace h2 := weakenE (q:=p) h2 (by intro n; simp [p] <;> omega)
 replace h3 := weakenE (q:=p) h3 (by intro n; simp [p] <;> omega)
 let f : Poly := 10+10*p+3*p.comp (X+2*p)
 refine ⟨f,?_⟩; intro phase x ref d s a b m hd valid h
 let ρ := fun o : Option α => o.elim 0 ref
 have D := hd.1; have H (o) : ρ o < d := by cases o with | none => dsimp [ρ]; omega | some j => exact (hd.2 j).2
 have V (o) : s.reg (ρ o) ≤ b := by cases o with | none => exact h.cursor | some j => exact (h.env j).trans h.ab
 let s1 := (t.1.1.code ρ d).exec x s; let s2 := (t.2.1.1.code ρ (d+1)).exec x s1; let s3 := (t.2.2.1.code ρ (d+2)).exec x s2
 have H2 (o) := Nat.lt_succ_of_lt (H o); have H3 (o) := Nat.lt_succ_of_lt (H2 o)
 have F1 := (E.code_spec t.1.1 x ρ d H s).2.1; have F2 := (E.code_spec t.2.1.1 x ρ (d+1) H2 s1).2.1; have F3 := (E.code_spec t.2.2.1 x ρ (d+2) H3 s2).2.1
 have len := h.len.trans h.ab; have bm := h.bm
 obtain ⟨o1,r1,w1⟩ := h1 x ρ d s b m H len V bm h.regs
 obtain ⟨o2,r2,w2⟩ := h2 x ρ (d+1) s1 b (m+p.eval b) H2 len (fun j => (F1 _ (H j)).le.trans (V j)) (by omega) r1
 obtain ⟨o3,r3,w3⟩ := h3 x ρ (d+2) s2 b (m+p.eval b+p.eval b) H3 len (fun j => (F2 _ (H2 j)).le.trans ((F1 _ (H j)).le.trans (V j))) (by omega) r2
 have idx : s3.reg d ≤ p.eval b := (F3 _ (by omega)).le.trans ((F2 _ (by omega)).le.trans o1)
 have idx' : s3.reg (d+1) ≤ p.eval b := (F3 _ (by omega)).le.trans o2
 have idx'' : s3.reg (d+2) ≤ p.eval b := o3
 have fr (j) (hj : j<d) : s3.reg j = s.reg j := (F3 j (by omega)).trans ((F2 j (by omega)).trans (F1 j hj))
 have pbm := mono p bm
 have W : s3.work ≤ s.work+3*p.eval (m+2*p.eval m) := by
   change s1.work ≤ _ at w1; change s2.work ≤ _ at w2; change s3.work ≤ _ at w3
   have A := mono p (Nat.le_add_right m (2*p.eval m)); have B := mono p (show m+p.eval b ≤ m+2*p.eval m by omega); have C := mono p (show m+p.eval b+p.eval b ≤ m+2*p.eval m by omega); omega
 let u := (d,t.1.2); let v := (d+1,t.2.1.2); let w := (d+2,t.2.2.2)
 have sum : span (evalReg s3 u,evalReg s3 v,evalReg s3 w) ≤ 3*p.eval b := by dsimp [u,v,w,evalReg,span]; omega
 change Out _ _ _ _ s ((regClause Script.ports phase u v w).exec x s3)
 cases phase with
 | header =>
   obtain ⟨re,_,we⟩ := regClause_header x s3 Script.ports u v w (by decide) (by dsimp [v,Script.ports]; omega) (by dsimp [w,Script.ports]; omega)
   constructor
   · simp [re,Script.ports,fr 0 (by omega)]; exact h.cursor.trans (by omega)
   · intro j; rw [re]; by_cases c : j=2
     · subst j; simp [Script.ports,fr 2 (by omega),f]; have := h.regs 2; omega
     · by_cases e : j=1
       · subst j; simp [Script.ports,fr 1 (by omega),f]; have := h.regs 1; omega
       · simp [Script.ports,Function.update_of_ne c,Function.update_of_ne e,f]; have := r3 j; change s3.reg j ≤ _ at this; omega
   · rw [we]; simp [f]; omega
 | data =>
   obtain ⟨re,_,we⟩ := regClause_data x s3 Script.ports ((fr 3 (by omega)).trans valid.1) ((fr 4 (by omega)).trans valid.2) u v w
   constructor
   · simp [re,fr 0 (by omega)]; exact h.cursor.trans (by omega)
   · intro j; rw [re]; have := r3 j; change s3.reg j ≤ _ at this; simp [f]; omega
   · simp [f]; omega

theorem script_limit (h : AllE) (s : Script α) : ∃ p, Limit s p := by
 induction s with
 | empty => exact ⟨_,empty⟩
 | advance e => obtain ⟨p,he⟩ := h e; exact ⟨_,advance e he⟩
 | clause t => exact clause h t
 | cat a b ia ib => obtain ⟨p,hp⟩ := ia; obtain ⟨q,hq⟩ := ib; exact ⟨_,cat hp hq⟩
 | guard e y n iy ino => obtain ⟨p,hp⟩ := h e; obtain ⟨q,hq⟩ := iy; obtain ⟨r,hr⟩ := ino; exact ⟨_,guard hp hq hr⟩
 | range e b ih => obtain ⟨p,hp⟩ := h e; obtain ⟨q,hq⟩ := ih; exact range hp hq
end
end Window.Stream.Resources
end

-- ProgramWork
section
/- Polynomial work bound for the complete two-pass register program. -/
namespace Window.Stream.Resources
open Compact.Reg Polynomial
noncomputable section
theorem program_work (hE : AllE) (plan : Plan Empty) : ∃ P : Poly, ∀ x, (plan.program.exec x S.init).work ≤ P.eval x.length := by
 obtain ⟨p,hp⟩ := script_limit hE plan.lower
 let B : Poly := X+2+p.comp (X+1)
 refine ⟨10+5*B+p.comp B,?_⟩; intro x
 let a := (P.inc 4 : P Nat).exec x S.init; let b := (plan.lower.code .header Plan.noRef 5).exec x a
 let c := ((P.seq (.inc 1) (.seq (.emit 1) (.seq (.emit 2) (.zero 0)))) : P Nat).exec x b
 have hd : Scope Plan.noRef 5 := ⟨by decide,fun j => nomatch j⟩
 have va : Valid a := ⟨rfl,rfl⟩
 have inp : Inp x Plan.noRef a x.length x.length (x.length+1) := ⟨le_rfl,(fun j => nomatch j),Nat.zero_le _,fun j => by by_cases e : j=4 <;> simp [a,P.exec,S.put,S.init,Function.update,e],le_rfl,by omega⟩
 have obt := hp .header x Plan.noRef 5 a _ _ _ hd va inp
 have vb : Valid b := (scopeFrame plan.lower .header x Plan.noRef 5 a hd va).1
 have vc : Valid c := ⟨by simpa [c,P.exec,S.put] using vb.1,by simpa [c,P.exec,S.put] using vb.2⟩
 have hmono : p.eval x.length ≤ p.eval (x.length+1) := mono p (by omega)
 have regs (j) : b.reg j ≤ x.length+1+p.eval x.length := obt.regs j
 have wk : b.work ≤ 1+p.eval (x.length+1) := obt.work
 have cr (j) : c.reg j ≤ B.eval x.length := by
   have := regs j; have := regs 1; by_cases u : j=0 <;> by_cases v : j=1 <;> simp [c,P.exec,S.put,Function.update,u,v,B] <;> omega
 have cinp : Inp x Plan.noRef c x.length x.length (B.eval x.length) := ⟨le_rfl,(fun j => nomatch j),by simp [c,P.exec,S.put],cr,le_rfl,by simp [B]; omega⟩
 have out := hp .data x Plan.noRef 5 c _ _ _ hd vc cinp
 have cw : c.work ≤ 10+5*B.eval x.length := by
   have := regs 0; have := regs 1; have := regs 2; simp [c,P.exec,S.put,B]; omega
 change ((plan.lower.code .data Plan.noRef 5).exec x c).work ≤ _
 simpa using (out.work.trans (Nat.add_le_add_right cw _))
end
end Window.Stream.Resources
end

-- PrefixInit
section
namespace Window.Stream.Prefix
open Turing OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
local instance kFinI2 (M : Turing.FinTM2) : Fintype M.K := M.kFin
local instance ΛFinI2 (M : Turing.FinTM2) : Fintype M.Λ := M.ΛFin
local instance σFinI2 (M : Turing.FinTM2) : Fintype M.σ := M.σFin
variable (V : NPVerifier)
local instance : ∀ k, Fintype ((tm V).Γ k) := V.finiteAlphabet

def paddr (tag : Nat) (i : E α) : E α := E.addrE (.const tag) (.const 0) (.const 0) i (.const 1)
def flag (tag : Nat) (a : Nat → Bool) (i : Nat) := a (addr (tag,0,0,i) 1)
def monoT (j : E α) : Tree α Bool := .ask (paddr 5 (.add j (.const 1))) (.ask (paddr 5 j) (.ret true) (.ret false)) (.ret true)
def Mono (W : Nat) (a : Nat → Bool) := ∀ j, j+1 < W → flag 5 a (j+1) = true → flag 5 a j = true
def Repr (W : Nat) (a : Nat → Bool) (w : List Bool) := ∀ i, w[i]? = if i < W ∧ flag 5 a i = true then some (flag 1 a i) else none
private theorem decode {a W} (h : Mono W a) : ∃ w : List Bool, w.length ≤ W ∧ Repr W a w := by
 let bad (i : Nat) := W ≤ i ∨ flag 5 a i = false
 have ex : ∃ i, bad i := ⟨W,Or.inl le_rfl⟩
 let n := Nat.find ex
 have hn : n ≤ W := Nat.find_min' ex (Or.inl le_rfl : bad W)
 have hi (i) : i < n ↔ i < W ∧ flag 5 a i = true := by
   constructor
   · intro hl; have := Nat.find_min ex hl; simp [bad] at this; exact this
   · rintro ⟨hw,hp⟩; by_contra! hh
     have back : ∀ d, n+d < W → flag 5 a (n+d) = true → flag 5 a n = true := by
       intro d; induction d with
       | zero => simp
       | succ d ih => intro hd hp; exact ih (by omega) (h _ hd hp)
     have hf := Nat.find_spec ex; change W ≤ n ∨ flag 5 a n = false at hf
     obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hh
     specialize back d hw hp; grind
 refine ⟨(List.range n).map (flag 1 a),by simpa,?_⟩
 intro i; by_cases hl : i < n
 · simp [List.getElem?_map,List.getElem?_eq_getElem,hl,(hi i).mp hl]
 · simp [List.getElem?_map,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hl : (List.range n).length ≤ i),mt (hi i).mpr hl]

def witT (W j : E α) : Tree α (Option Bool) := .cond (.sub W j) (.ask (paddr 5 j) (.ask (paddr 1 j) (.ret (some true)) (.ret (some false))) (.ret none)) (.ret none)
def inputT (W i : E α) : Tree α (Option Bool) :=
 let s := E.add (.len) (.const 1); let b := E.add s (.len)
 .cond (.sub (.len) i) (.ret (some true)) (.cond (.sub s i) (.ret (some false)) (.cond (.sub b i) (.cond (.read (.sub i s)) (.ret (some true)) (.ret (some false))) (witT W (.sub i b))))
private theorem witSpec (x) (v : α → Nat) (W j a w) (h : Repr (E.val x v W) a w) : ((Tree.eval x v (witT W j)).run a) = w[E.val x v j]? := by
 rw [h _]; by_cases hj : E.val x v j < E.val x v W <;> cases h5 : flag 5 a (E.val x v j) <;> cases h1 : flag 1 a (E.val x v j) <;> simp_all [witT,paddr,Tree.eval,E.val,flag,Q.run,Nat.sub_eq_zero_iff_le, show (E.val x v W - E.val x v j ≠ 0) ↔ E.val x v j < E.val x v W by omega]
private theorem inputSpec (x) (v : α → Nat) (W i a w) (h : Repr (E.val x v W) a w) : ((Tree.eval x v (inputT W i)).run a) = (pairBits (x,w))[E.val x v i]? := by
 let k := E.val x v i
 have sub (m n : Nat) : m-n ≠ 0 ↔ n < m := by omega
 have hb : pairBits (x,w) = ((List.replicate x.length true ++ [false]) ++ x) ++ w := by simp [pairBits,encodeWord,List.append_assoc]
 simp only [inputT,Tree.eval,E.val,sub,hb,List.getElem?_append,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,show E.val x v i = k from rfl]
 split_ifs <;> first | rfl | (simp_all [Q.run,List.getElem?_replicate,List.getElem?_eq_getElem] <;> done) | skip
 all_goals try omega
 all_goals first | exact witSpec _ _ _ _ _ _ h | skip
 all_goals
   have hl : k-(x.length+1) < x.length := by omega
   simp_all [Q.run,List.getElem?_eq_getElem]
private def pickT (j : β → E α) (d : β) : List β → Tree α β
 | [] => .ret d
 | b::bs => .ask (j b) (.ret b) (pickT j d bs)
def readT [Fintype β] (kind : Nat) (t : E α) (k : Nat) (i : E α) (d : β) :=
 pickT (fun b => E.addrE (.const kind) t (.const k) i (.const (num b))) d (all β)
@[simp] theorem eval_readT [Fintype β] (x) (v : α → Nat) (kind t k i) (d : β) :
 Tree.eval x v (readT kind t k i d) = readVal (kind,E.val x v t,k,E.val x v i) d := by
 unfold readT readVal; induction all β with
 | nil => rfl
 | cons b bs ih => simp only [pickT,Tree.eval,E.val_addrE,E.val,pick,ih]

def liftE : E α → E (Option α)
 | .var j => .var (some j) | .const n => .const n | .len => .len | .read i => .read (liftE i)
 | .add a b => .add (liftE a) (liftE b) | .sub a b => .sub (liftE a) (liftE b) | .mul a b => .mul (liftE a) (liftE b) | .cond c a b => .cond (liftE c) (liftE a) (liftE b)
@[simp] theorem liftSpec (x) (v : α → Nat) (j) (e : E α) : E.val x (fun o => o.elim j v) (liftE e) = E.val x v e := by induction e <;> simp_all [liftE,E.val]
def eqT [DecidableEq β] (p q : Tree α β) := p.bind fun b => q.bind fun c => .ret (decide (b=c))
@[simp] theorem eqSpec [DecidableEq β] (x v a) (p q : Tree α β) : ((eqT p q).eval x v).run a = true ↔ (p.eval x v).run a = (q.eval x v).run a := by simp [eqT,Tree.eval,Q.run]
def cellT (k : (tm V).K) (W i : E α) : Tree α Bool := by
 classical
 let inp : Tree α (Option ((tm V).Γ k)) := if e : k = (tm V).k₀ then e.symm ▸ ((inputT W i).bind fun z => .ret (z.map V.computation.inputAlphabet.invFun)) else .ret none
 exact eqT (readT 4 (.const 0) (num k) i none) inp
def perK (b W : E α) (k : (tm V).K) : Plan α := .range b (.tree (cellT V k (liftE W) (.var none)))
def initPlan (b W : E α) : Plan α := by
 classical exact .cat (.range (.sub W (.const 1)) (.tree (monoT (.var none)))) (.cat (.tree (eqT (readT 2 (.const 0) 0 (.const 0) (none : Option (tm V).Λ)) (.ret (some (tm V).main)))) (.cat (.tree (eqT (readT 3 (.const 0) 0 (.const 0) (tm V).initialState) (.ret (tm V).initialState))) (((all (tm V).K).map (perK V b W)).foldr Plan.cat .empty)))
private theorem allPlans (x) (v : α → Nat) (a) (ps : List (Plan α)) : (∀ q ∈ Plan.eval x v (ps.foldr Plan.cat .empty), q.run a = true) ↔ ∀ p ∈ ps, ∀ q ∈ p.eval x v, q.run a = true := by
 induction ps with | nil => simp [Plan.eval] | cons p ps ih => simp only [List.foldr_cons,Plan.eval,List.forall_mem_append,ih,List.forall_mem_cons]
private theorem monoSpec (x) (v : α → Nat) (a) (j : E α) : ((monoT j).eval x v).run a = true ↔ (flag 5 a (j.val x v+1) = true → flag 5 a (j.val x v) = true) := by cases h : flag 5 a (j.val x v+1) <;> simp_all [flag,monoT,paddr,Tree.eval,E.val,Q.run]
private theorem cellSpec (x) (v : α → Nat) (a W i k w) (h : Repr (E.val x v W) a w) : ((cellT V k W i).eval x v).run a = true ↔ (((row (tm V) 0).run a).s k (E.val x v i)).run a = ((initial V x w).stk k)[E.val x v i]? := by
 classical
 by_cases e : k = (tm V).k₀
 · subst k; simp [cellT,Tree.eval,E.val,Q.run,row,initial,initList,inputSpec x v W i a w h,List.getElem?_map]
 · simp [cellT,e,Tree.eval,E.val,Q.run,row,initial,initList]

def Pass (x) (v : α → Nat) (a) (p : Plan α) := ∀ q ∈ p.eval x v, q.run a = true
private theorem monoPart (x) (v : α → Nat) (a) (W : E α) : Pass x v a (.range (.sub W (.const 1)) (.tree (monoT (.var none)))) ↔ Mono (W.val x v) a := by
 simp only [Pass,Plan.eval,List.forall_mem_flatMap,List.mem_range,List.forall_mem_singleton,monoSpec,E.val,Option.elim_none,Mono]; apply forall_congr'; intro j; have h : j < W.val x v - 1 ↔ j+1 < W.val x v := by omega
 rw [h]
private theorem initGiven (x) (v : α → Nat) (a b W w) (h : Repr (E.val x v W) a w) : Pass x v a (initPlan V b W) ↔ Mono (E.val x v W) a ∧ matchV a ((row (tm V) 0).run a) (initial V x w) (b.val x v) := by
 classical
 unfold initPlan Pass
 rw [Plan.eval,List.forall_mem_append]
 apply and_congr (monoPart x v a W)
 simp only [Plan.eval,List.forall_mem_append,List.forall_mem_singleton,eqSpec,Tree.eval,eval_readT,E.val,Q.run,allPlans,List.forall_mem_map,mem_all,true_implies,perK,List.forall_mem_flatMap,List.mem_range,matchV,agrees,row,Q.run_seq,initial,initList]
 apply and_congr_right; intro _; apply and_congr_right; intro _
 apply forall_congr'; intro k; apply forall_congr'; intro i; apply forall_congr'; intro _
 simpa [row,Q.run,initial,initList,E.val] using cellSpec V x (fun o : Option α => o.elim i v) a (liftE W) (.var none) k w (by simpa using h)

theorem init_sound (x) (v : α → Nat) (a b W) (h : Pass x v a (initPlan V b W)) : ∃ w : List Bool, w.length ≤ W.val x v ∧ matchV a ((row (tm V) 0).run a) (initial V x w) (b.val x v) := by
 have hm : Mono (W.val x v) a := (monoPart x v a W).mp ((List.forall_mem_append.mp h).1)
 obtain ⟨w,hw,hr⟩ := decode hm
 exact ⟨w,hw,((initGiven V x v a b W w hr).mp h).2⟩

def pstore (cs : Nat → (tm V).Cfg) (w : List Bool) (s : Slot) := if s.1 = 5 then (if s.2.2.2 < w.length then 1 else 0) else store (tm V) cs w s
private theorem pRow (cs w t n) : matchV (writer (pstore V cs w)) ((row (tm V) t).run (writer (pstore V cs w))) (cs t) n := by
 let f := pstore V cs w
 have hl := read_hit f (2,t,0,0) none (cs t).l rfl
 have hv := read_hit f (3,t,0,0) (tm V).initialState (cs t).var rfl
 simp only [row,Q.run_seq,Q.run]; refine ⟨hl,hv,?_⟩; intro k i _
 apply read_hit; simp [pstore,store,num]; exact congrArg (fun j : (tm V).K => num ((cs t).stk j)[i]?) ((Fintype.equivFin (tm V).K).symm_apply_apply k)
theorem init_complete (x) (v : α → Nat) (b W) (w : List Bool) (hw : w.length ≤ E.val x v W) (cs : Nat → (tm V).Cfg) (hc : cs 0 = initial V x w) : ∃ a, Pass x v a (initPlan V b W) ∧ ∀ t n, matchV a ((row (tm V) t).run a) (cs t) n := by
 let a := writer (pstore V cs w)
 have hp (j) : flag 5 a j = true ↔ j < w.length := by simp [flag,a,pstore]
 have hr : Repr (W.val x v) a w := by
   intro i; simp only [hp]; by_cases hi : i < w.length
   · simp [hi,lt_of_lt_of_le hi hw,flag,a,pstore,store,List.getElem?_eq_getElem]
   · simp [hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]
 refine ⟨a,(initGiven V x v a b W w hr).mpr ⟨fun j _ hj => (hp j).mpr (by have := (hp _).mp hj; omega), hc ▸ pRow V cs w 0 _⟩,pRow V cs w⟩

private def GoodW (x w a t) := matchV a ((row (tm V) t).run a) (hist V x w t) (width V x t)
private theorem trans_good (x w a t) (ht : t < horizon V x) (g : GoodW V x w a t) : (∀ q ∈ trans V x t, q.run a = true) ↔ GoodW V x w a (t+1) := by
 apply equal_transfer; rw [Q.run_seq]; unfold hist; rw [Function.iterate_succ_apply']; apply next_correct
 have eqw : width V x (t+1) + loss (tm V) = width V x t := by
   unfold width; rw [show horizon V x-t = (horizon V x-(t+1))+1 by omega,Nat.add_mul]; omega
 rwa [eqw]
private theorem out_good (x w) (hw : w.length ≤ bound V x) (a) (g : GoodW V x w a (horizon V x)) : (out V x).run a = true ↔ V.verify (x,w) = true := by
 have hh := g.2.2 (tm V).k₁ 0 (by simp [width]); rw [hist_last _ _ _ hw] at hh
 simp only [finish,haltList,dif_pos rfl,List.getElem?_cons_zero] at hh
 simpa [out,cell,Q.run,hh] using (show _ ↔ _ from (Iff.rfl : V.verify (x,w) = true ↔ _))

/-- Drop-in replacement for the initial block of `Window.tests`. -/
theorem prefix_correct (x) (v : α → Nat) (b W : E α) (hb : b.val x v = width V x 0) (hW : W.val x v = bound V x) :
 V.Accepts x ↔ ∃ a, ∀ q ∈ Plan.eval x v (initPlan V b W) ++ ((List.range (horizon V x)).flatMap (trans V x) ++ [out V x]), q.run a = true := by
 constructor
 · rintro ⟨w,hw,hv⟩
   obtain ⟨a,hi,hr⟩ := init_complete V x v b W w (hW.symm ▸ hw) (hist V x w) rfl
   refine ⟨a,List.forall_mem_append.mpr ⟨hi,List.forall_mem_append.mpr ⟨List.forall_mem_flatMap.mpr ?_,?_⟩⟩⟩
   · intro t ht; exact (trans_good V x w a t (List.mem_range.mp ht) (hr t _)).mpr (hr _ _)
   · simpa using (out_good V x w hw a (hr _ _)).mpr hv
 · rintro ⟨a,h⟩; rw [List.forall_mem_append,List.forall_mem_append,List.forall_mem_flatMap] at h
   obtain ⟨w,hw,hi⟩ := init_sound V x v a b W h.1
   rw [hb] at hi; rw [hW] at hw
   have g (t) (ht : t ≤ horizon V x) : GoodW V x w a t := by
     induction t with
     | zero => exact hi
     | succ t ih => exact (trans_good V x w a t (by omega) (ih (by omega))).mp (h.2.1 _ (List.mem_range.mpr (by omega)))
   exact ⟨w,hw,(out_good V x w hw a (g _ le_rfl)).mp (h.2.2 _ (by simp))⟩
theorem prefix_sat (x) (v : α → Nat) (b W : E α) (hb : b.val x v = width V x 0) (hW : W.val x v = bound V x) :
 V.Accepts x ↔ (compile (Plan.eval x v (initPlan V b W) ++ ((List.range (horizon V x)).flatMap (trans V x) ++ [out V x]))).Satisfiable := by rw [compile_correct]; exact prefix_correct V x v b W hb hW
end
end Window.Stream.Prefix
end

-- TransitionTemplates
section
/- Reification of bounded tableau transitions. See LICENSE.openai. -/
namespace Window.Stream
open Turing TM2
noncomputable section
local instance kFinI3 (M : Turing.FinTM2) : Fintype M.K := M.kFin
local instance ΛFinI3 (M : Turing.FinTM2) : Fintype M.Λ := M.ΛFin
local instance σFinI3 (M : Turing.FinTM2) : Fintype M.σ := M.σFin
/-- Same query skeleton and related leaves (which may contain tapes). -/
inductive Sync (R : β → γ → Prop) : Q β → Q γ → Prop where
 | ret {a b} : R a b → Sync R (.ret a) (.ret b)
 | ask {j y n y' n'} : Sync R y y' → Sync R n n' → Sync R (.ask j y n) (.ask j y' n')
namespace Sync
theorem bind {R : β → γ → Prop} {S : δ → ε → Prop} {p q} (h : Sync R p q)
 (f : β → Q δ) (g : γ → Q ε) (hh : ∀ a b, R a b → Sync S (f a) (g b)) : Sync S (p.seq f) (q.seq g) := by
 induction h with | ret h => exact hh _ _ h | ask _ _ hy hn => exact .ask hy hn
theorem reflQ (q : Q β) : Sync Eq q q := by induction q with | ret _ => exact .ret rfl | ask _ _ _ ih jh => exact .ask ih jh
theorem eqQ {p q : Q β} (h : Sync Eq p q) : p=q := by induction h <;> congr
end Sync
private def pickT (j : β → E α) (d : β) : List β → Tree α β
 | [] => .ret d
 | b::bs => .ask (j b) (.ret b) (pickT j d bs)
def readT [Fintype β] (kind : Nat) (t : E α) (k : Nat) (i : E α) (d : β) :=
 pickT (fun b => E.addrE (.const kind) t (.const k) i (.const (num b))) d (all β)
@[simp] theorem eval_readT [Fintype β] (x) (v : α → Nat) (kind t k i) (d : β) :
 Tree.eval x v (readT kind t k i d) = readVal (kind,E.val x v t,k,E.val x v i) d := by
 unfold readT readVal; induction all β with
 | nil => rfl
 | cons b bs ih => simp only [pickT,Tree.eval,E.val_addrE,E.val,pick,ih]
abbrev TTape (α) (M : FinTM2) := (k : M.K) → E α → Tree α (Option (M.Γ k))
structure TView (α) (M : FinTM2) where
 l : Option M.Λ
 v : M.σ
 s : TTape α M
variable {M : FinTM2}
def TapeSpec (x) (v : α → Nat) (s : TTape α M) (p : Tape M) := ∀ k i, Tree.eval x v (s k i) = p k (E.val x v i)
def ViewSpec (x) (v : α → Nat) (a : TView α M) (b : View M) := a.l=b.l ∧ a.v=b.v ∧ TapeSpec x v a.s b.s
private def pushT (s : TTape α M) (k : M.K) (a : M.Γ k) : TTape α M :=
 Function.update s k (fun i => .cond i (s k (.sub i (.const 1))) (.ret (some a)))
private def popT (s : TTape α M) (k : M.K) : TTape α M := Function.update s k (fun i => s k (.add i (.const 1)))
private theorem pushSpec {x v} {s : TTape α M} {p} (h : TapeSpec x v s p) (k a) : TapeSpec x v (pushT s k a) (Function.update p k (fun | 0 => .ret (some a) | i+1 => p k i)) := by
 intro j i; by_cases e : j=k
 · subst j; simp only [pushT,Function.update_self,Tree.eval,h k _,E.val]; cases E.val x v i <;> simp
 · simpa [pushT,e] using h j i
private theorem popSpec {x v} {s : TTape α M} {p} (h : TapeSpec x v s p) (k) : TapeSpec x v (popT s k) (Function.update p k (fun i => p k (i+1))) := by
 intro j i; by_cases e : j=k
 · subst j; simpa only [popT,Function.update_self,E.val] using h k (.add i (.const 1))
 · simpa [popT,e] using h j i

def stepT (q : Stmt M.Γ M.Λ M.σ) (w : M.σ) (s : TTape α M) : Tree α (TView α M) := match q with
 | .push k f p => stepT p w (pushT s k (f w))
 | .peek k f p => (s k (.const 0)).bind fun z => stepT p (f w z) s
 | .pop k f p => (s k (.const 0)).bind fun z => stepT p (f w z) (popT s k)
 | .load f p => stepT p (f w) s
 | .branch f p r => if f w then stepT p w s else stepT r w s
 | .goto f => .ret ⟨some (f w),w,s⟩
 | .halt => .ret ⟨none,w,s⟩
private theorem stepSpec (x) (v : α → Nat) (q : Stmt M.Γ M.Λ M.σ) (w s p) (h : TapeSpec x v s p) :
 Sync (ViewSpec x v) (Tree.eval x v (stepT q w s)) (sstep q w p) := by
 induction q generalizing s p w with
 | push k f q ih => exact ih _ _ _ (pushSpec h _ _)
 | peek k f q ih => simp only [stepT,sstep,Tree.eval_bind,h k _,E.val]; apply (Sync.reflQ _).bind; rintro _ b rfl; exact ih _ _ _ h
 | pop k f q ih => simp only [stepT,sstep,Tree.eval_bind,h k _,E.val]; apply (Sync.reflQ _).bind; rintro _ b rfl; exact ih _ _ _ (popSpec h _)
 | load f q ih => exact ih _ _ _ h
 | branch f q r ih jh => cases e : f w <;> simp [stepT,sstep,e,ih _ _ _ h,jh _ _ _ h]
 | goto | halt => exact .ret ⟨rfl,rfl,h⟩

def nextT (a : TView α M) : Tree α (TView α M) := match a.l with
 | none => .ret a
 | some l => stepT (M.m l) a.v a.s
private theorem nextSpec (x) (v : α → Nat) (a : TView α M) (b) (h : ViewSpec x v a b) :
 Sync (ViewSpec x v) (Tree.eval x v (nextT a)) (next b) := by
 obtain ⟨hl,hv,hs⟩ := h
 cases e : b.l with
 | none => simp only [nextT,next,hl,e,Tree.eval]; exact .ret ⟨hl,hv,hs⟩
 | some l => simp only [nextT,next,hl,e,hv]; exact stepSpec _ _ _ _ _ _ hs
variable (M) [∀ k, Fintype (M.Γ k)]
def rowT (t : E α) : Tree α (TView α M) :=
 (readT 2 t 0 (.const 0) (none : Option M.Λ)).bind fun l =>
 (readT 3 t 0 (.const 0) M.initialState).bind fun w =>
 .ret ⟨l,w,fun k i => readT 4 t (num k) i none⟩
private theorem rowSpec (x) (v : α → Nat) (t) : Sync (ViewSpec x v) (Tree.eval x v (rowT M t)) (row M (E.val x v t)) := by
 simp only [rowT,row,Tree.eval_bind,eval_readT,E.val]
 apply (Sync.reflQ _).bind; rintro _ l rfl
 apply (Sync.reflQ _).bind; rintro _ w rfl
 apply Sync.ret; exact ⟨rfl,rfl,fun k i => eval_readT ..⟩
def succT (t : E α) := (rowT M t).bind nextT
private theorem succSpec (x) (v : α → Nat) (t) : Sync (ViewSpec x v) (Tree.eval x v (succT M t)) ((row M (E.val x v t)).seq next) := by
 rw [succT,Tree.eval_bind]; exact (rowSpec ..).bind _ _ (nextSpec x v)
def sameT [DecidableEq β] (a b : Tree α β) : Tree α Bool := a.bind fun u => b.bind fun w => .ret (decide (u=w))
@[simp] theorem eval_sameT [DecidableEq β] (x) (v : α → Nat) (a b : Tree α β) : Tree.eval x v (sameT a b) = same (Tree.eval x v a) (Tree.eval x v b) := by simp only [sameT,same,Tree.eval_bind,Tree.eval]
private def projectLabel (q : Tree α (TView α M)) : Tree α (Option M.Λ) := q.bind fun a => .ret a.l
omit [∀ k, Fintype (M.Γ k)] in
private theorem eval_projectLabel (x) (v : α → Nat) (q : Tree α (TView α M)) (r) (h : Sync (ViewSpec x v) (Tree.eval x v q) r) :
 Tree.eval x v (projectLabel M q) = field M r View.l := by
 rw [projectLabel,Tree.eval_bind]; apply Sync.eqQ; apply h.bind; intro a b hab
 exact .ret hab.1
def transLabel (t : E α) := by classical exact sameT (projectLabel M (succT M t)) (projectLabel M (rowT M (.add t (.const 1))))
@[simp] theorem eval_transLabel (x) (v : α → Nat) (t) : Tree.eval x v (transLabel M t) = (by classical exact same (field M ((row M (E.val x v t)).seq next) View.l) (field M (row M (E.val x v t+1)) View.l)) := by
 classical
 simp only [transLabel,eval_sameT,eval_projectLabel _ _ _ _ _ (succSpec ..),eval_projectLabel _ _ _ _ _ (rowSpec ..),E.val]
private def projectState (q : Tree α (TView α M)) : Tree α (M.σ) := q.bind fun a => .ret a.v
omit [∀ k, Fintype (M.Γ k)] in
private theorem eval_projectState (x) (v : α → Nat) (q : Tree α (TView α M)) (r) (h : Sync (ViewSpec x v) (Tree.eval x v q) r) :
 Tree.eval x v (projectState M q) = field M r View.v := by
 rw [projectState,Tree.eval_bind]; apply Sync.eqQ; apply h.bind; intro a b hab
 exact .ret hab.2.1
def transState (t : E α) := by classical exact sameT (projectState M (succT M t)) (projectState M (rowT M (.add t (.const 1))))
@[simp] theorem eval_transState (x) (v : α → Nat) (t) : Tree.eval x v (transState M t) = (by classical exact same (field M ((row M (E.val x v t)).seq next) View.v) (field M (row M (E.val x v t+1)) View.v)) := by
 classical
 simp only [transState,eval_sameT,eval_projectState _ _ _ _ _ (succSpec ..),eval_projectState _ _ _ _ _ (rowSpec ..),E.val]
private def projectCell (q : Tree α (TView α M)) (k : M.K) (i : E α) : Tree α (Option (M.Γ k)) := q.bind fun a => a.s k i
omit [∀ k, Fintype (M.Γ k)] in
private theorem eval_projectCell (x) (v : α → Nat) (q : Tree α (TView α M)) (r) (h : Sync (ViewSpec x v) (Tree.eval x v q) r) (k : M.K) (i : E α) :
 Tree.eval x v (projectCell M q k i) = cell M r k (E.val x v i) := by
 rw [projectCell,Tree.eval_bind]; apply Sync.eqQ; apply h.bind; intro a b hab
 rw [hab.2.2 k i]; exact Sync.reflQ _
def transCell (t : E α) (k : M.K) (i : E α) := by classical exact sameT (projectCell M (succT M t) k i) (projectCell M (rowT M (.add t (.const 1))) k i)
@[simp] theorem eval_transCell (x) (v : α → Nat) (t) (k : M.K) (i : E α) : Tree.eval x v (transCell M t k i) = (by classical exact same (cell M ((row M (E.val x v t)).seq next) k (E.val x v i)) (cell M (row M (E.val x v t+1)) k (E.val x v i))) := by
 classical
 simp only [transCell,eval_sameT,eval_projectCell _ _ _ _ _ (succSpec ..),eval_projectCell _ _ _ _ _ (rowSpec ..),E.val]

/-- Specialization preserves both the order and the syntax of all tests of a transition. -/
theorem transitionBlock (x) (v : α → Nat) (t : E α) (pos : Nat → E α) (b : Nat)
 (hp : ∀ j < b, (pos j).val x v = j) :
 [Tree.eval x v (transLabel M t),Tree.eval x v (transState M t)] ++
 ((all M.K).flatMap fun k => (List.range b).map fun i => Tree.eval x v (transCell M t k (pos i))) =
 equalRows M ((row M (t.val x v)).seq next) (row M (t.val x v+1)) b := by
 classical
 simp only [eval_transLabel,eval_transState,eval_transCell,equalRows]; congr 1
 apply List.flatMap_congr; intro k _; apply List.map_congr_left; intro j hj
 rw [hp j (List.mem_range.mp hj)]
end
end Window.Stream
end

-- VerifierPlan
section
/- Closed verification plan assembled from the prefix (math09) and transition (math08) templates. -/
namespace Window.Stream
open Turing OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
local instance kFinI4 (M : Turing.FinTM2) : Fintype M.K := M.kFin
local instance ΛFinI4 (M : Turing.FinTM2) : Fintype M.Λ := M.ΛFin
local instance σFinI4 (M : Turing.FinTM2) : Fintype M.σ := M.σFin
private def powE (e : E α) : Nat → E α | 0 => .const 1 | n+1 => .mul (powE e n) e
private theorem vp (e : E α) (n x v) : (powE e n).val x v = (e.val x v)^n := by induction n <;> simp_all [powE,E.val,pow_succ]
private theorem reifiable (p : Polynomial Nat) (e : E α) : ∃ q : E α, ∀ x v, q.val x v = p.eval (e.val x v) := by
 induction p using Polynomial.induction_on' with
 | add p q hp hq => obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq; exact ⟨.add a b,by simp [E.val,ha,hb]⟩
 | monomial n c => exact ⟨.mul (.const c) (powE e n),by simp [E.val,vp]⟩
private def polE (p : Polynomial Nat) (e : E α) := (reifiable p e).choose
private theorem peval (p : Polynomial Nat) (e : E α) (x v) : (polE p e).val x v = p.eval (e.val x v) := (reifiable p e).choose_spec ..
variable (V : NPVerifier)
local instance : ∀ k, Fintype ((tm V).Γ k) := V.finiteAlphabet
private def witE : E α := polE V.witnessBound .len
private def horE : E α := polE V.computation.time (.add (.add (.mul (.const 2) .len) (witE V)) (.const 1))
private def widE (t : E α) := E.add (.mul (.sub (horE V) t) (.const (loss (tm V)))) (.const 1)
private theorem hv (x) (v : α → Nat) : (horE V).val x v = horizon V x := by simp [horE,witE,peval,E.val,horizon,CookLevin.NPVerifier.horizon]
private theorem wv (t : E α) (x v) : (widE V t).val x v = width V x (t.val x v) := by simp [widE,E.val,hv,width]
private def block (t : E α) : Plan α := .cat (.tree (transLabel (tm V) t)) (.cat (.tree (transState (tm V) t)) (((all (tm V).K).map fun k => Plan.range (widE V (.add t (.const 1))) (.tree (transCell (tm V) (t.rename some) k (.var none)))).foldr Plan.cat .empty))
private theorem fold_eval (ps : List (Plan α)) (x v) : (ps.foldr Plan.cat .empty).eval x v = ps.flatMap (Plan.eval x v) := by induction ps <;> simp_all [Plan.eval]
private theorem mapSingle (l : List γ) (f : γ → β) : (l.map fun j => [f j]).flatten = l.map f := by induction l <;> simp_all
private theorem block_eval (t : E α) (x v) : (block V t).eval x v = trans V x (t.val x v) := by
 classical
 simp [block,Plan.eval,fold_eval,List.flatMap_map,Function.comp_def,wv,E.val,trans,equalRows,List.flatMap_def,List.map_map,mapSingle]
private def lastT : Tree α Bool := by classical exact sameT (Prefix.readT 4 (horE V) (num (tm V).k₁) (.const 0) none) (.ret (some (V.computation.outputAlphabet.invFun true)))
private theorem last_run (x) (v : α → Nat) (a) : ((lastT V).eval x v).run a = (out V x).run a := by classical simp [lastT,Tree.eval,hv,E.val,out,cell,row,same,Q.run]
def verifierPlan : Plan Empty := .cat (Prefix.initPlan V (widE V (.const 0)) (witE V)) (.cat (.range (horE V) (block V (.var none))) (.tree (lastT V)))
theorem verifierPlan_correct (x) : V.Accepts x ↔ ((verifierPlan V).packed x).Satisfiable := by
 rw [Plan.packed,pack_iff,forest_iff,Prefix.prefix_correct V x Plan.noRef (widE V (.const 0)) (witE V) (by simp [wv,E.val]) (by simp [witE,peval,E.val,bound])]
 simp only [verifierPlan,Plan.eval,hv,block_eval,E.val,Option.elim_none,List.forall_mem_append,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,last_run]
end
end Window.Stream
end

-- WindowProducer
section
/- Private finite-register tableau producer. Based on the OpenAI API, see LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
def newFormula (V : NPVerifier) := (verifierPlan V).packed
def emitProgram (V : NPVerifier) := (verifierPlan V).program.finite
theorem emit_words (V : NPVerifier) (x) : ((emitProgram V).exec x S.init).words = formulaWords (newFormula V x) := by rw [emitProgram,P.finite_exec]; exact Plan.program_words _ _
theorem newFormula_equiv (V : NPVerifier) (x) : (newFormula V x).Satisfiable ↔ (Window.formula V x).Satisfiable := (verifierPlan_correct _ _).symm.trans (Window.correct ..)
theorem emit_work_of (h : Resources.AllE) (V : NPVerifier) : ∃ P : Polynomial Nat, ∀ x, ((emitProgram V).exec x S.init).work ≤ P.eval x.length := by
 obtain ⟨p,hp⟩ := Resources.program_work h (verifierPlan V); exact ⟨p,fun x => by rw [emitProgram,P.finite_exec]; exact hp x⟩
end
end Window.Stream
end

-- AllExprBudget
section
namespace Window.Stream.Resources
open Compact.Reg Polynomial
noncomputable section
private def B : Poly := 10+10*X+4*X*X
private theorem combineW (op : E.Op) (d x) (s : S Nat) (m : Nat) (h : ∀ j, s.reg j ≤ m) :
 ((op.combine d).exec x s).work ≤ s.work+B.eval m := by
 have h0 := h d; have h1 := h (d+1); have h2 := h (d+2)
 have hm := Nat.mul_le_mul h1 (Nat.add_le_add_left (Nat.mul_le_mul_left 3 h2) 2)
 cases op <;> simp [E.Op.combine,P.exec,copy_exec,accumulate_exec,minus_exec,madd_exec,S.put, B] <;> nlinarith
private theorem combineO (op : E.Op) {i j n : Nat} (hi : i ≤ n) (hj : j ≤ n) : op.eval i j ≤ B.eval n := by
 have hh := Nat.mul_le_mul hi hj
 cases op <;> simp [E.Op.eval,B] <;> first | omega | nlinarith
private theorem binBound (op : E.Op) (l r e : E α)
 (eqc : ∀ (ref : α → Nat) d, e.code ref d = .seq (l.code ref (d+1)) (.seq (r.code ref (d+2)) (op.combine d)))
 {p q : Poly} (hp : ELimit l p) (hq : ELimit r q) : ∃ f, ELimit e f := by
 let k := X+p+q
 refine ⟨p+q+q.comp (X+p)+B.comp k,?_⟩
 intro x ref d s a m hd hl hv ham hr
 let t := (l.code ref (d+1)).exec x s
 let u := (r.code ref (d+2)).exec x t
 have hd1 j := Nat.lt_succ_of_lt (hd j)
 have hd2 j := Nat.lt_succ_of_lt (hd1 j)
 obtain ⟨ot,rt,wt⟩ := hp x ref (d+1) s a m hd1 hl hv ham hr
 change t.reg _ ≤ _ at ot; change ∀ j, t.reg j ≤ _ at rt; change t.work ≤ _ at wt
 have ft := (E.code_spec l x ref (d+1) hd1 s).2.1
 have vt (j) : t.reg (ref j) ≤ a := (ft _ (hd1 j)).le.trans (hv j)
 obtain ⟨ou,ru,wu⟩ := hq x ref (d+2) t a _ hd2 hl vt (by omega) rt
 change u.reg _ ≤ _ at ou; change ∀ j, u.reg j ≤ _ at ru; change u.work ≤ _ at wu
 have fu := (E.code_spec r x ref (d+2) hd2 t).2.1
 have hleft : u.reg (d+1) ≤ p.eval a := (fu _ (by omega)).le.trans ot
 have co := combineO op (n:=k.eval a) (hleft.trans (by simp [k]; omega)) (ou.trans (by simp [k]))
 have pam := mono p ham; have qam := mono q ham
 have cw := combineW op d x u (k.eval m) (fun j => (ru j).trans (by simp [k]; omega))
 have wq := mono q (Nat.add_le_add_left pam m)
 rw [eqc]; change ((op.combine d).exec x u).reg d ≤ _ ∧ (∀ j, ((op.combine d).exec x u).reg j ≤ _) ∧ _
 rw [(E.combine_spec op d x u).1,Function.update_self]
 refine ⟨?_,?_,?_⟩
 · simp; omega
 · intro j; by_cases h : j=d
   · subst j; simp; omega
   · rw [Function.update_of_ne h]; have := ru j; simp; omega
 · change ((op.combine d).exec x u).work ≤ _; simp; omega

theorem all_expr : AllE := by
 intro α e
 induction e with
 | var j =>
   refine ⟨2+4*X,?_⟩; intro x ref d s a m hd hl hv ham hr
   have h := hv j; have g := hr d
   simp [E.code,copy_exec x s (Nat.ne_of_lt (hd j))]; refine ⟨by omega,?_,by omega⟩
   intro i; by_cases H : i=d <;> simp [H,Function.update_of_ne] <;> have := hr i <;> omega
 | const n =>
   refine ⟨1+C n+X,?_⟩; intro x ref d s a m hd hl hv ham hr
   have g := hr d
   simp [E.code,E.bump_exec]; refine ⟨by omega,?_,by omega⟩; intro i; by_cases H : i=d <;> simp [H,Function.update_of_ne] <;> have := hr i <;> omega
 | len =>
   refine ⟨1+2*X,?_⟩; intro x ref d s a m hd hl hv ham hr
   have g := hr d
   simp [E.code,P.exec,S.put]; refine ⟨by omega,?_,by omega⟩
   intro i; by_cases H : i=d <;> simp [H,Function.update_of_ne] <;> have := hr i <;> omega
 | add l r il ir | sub l r il ir | mul l r il ir =>
   obtain ⟨p,hp⟩ := il; obtain ⟨q,hq⟩ := ir
   first | exact binBound .add l r _ (fun _ _ => rfl) hp hq | exact binBound .sub l r _ (fun _ _ => rfl) hp hq | exact binBound .mul l r _ (fun _ _ => rfl) hp hq
 | read i ih =>
   obtain ⟨p,hp⟩ := ih; refine ⟨1+X+3*p,?_⟩
   intro x ref d s a m hd hl hv ham hr
   let t := (i.code ref d).exec x s
   obtain ⟨o,r,w⟩ := hp x ref d s a m hd hl hv ham hr
   change t.reg d ≤ _ at o; change ∀ j, t.reg j ≤ _ at r; change t.work ≤ _ at w
   have pam := mono p ham
   change (t.put d _ _).reg d ≤ _ ∧ (∀ j, (t.put d _ _).reg j ≤ _) ∧ (t.put d _ _).work ≤ _
   simp [S.put]; constructor
   · split <;> omega
   · constructor
     · intro j; by_cases H : j=d
       · subst j; simp; split <;> omega
       · rw [Function.update_of_ne H]; have := r j; omega
     · change t.work + (1+t.reg d+t.reg d+x.length) ≤ _; omega
 | cond c y n ic iy inn =>
   obtain ⟨p,hp⟩ := ic; obtain ⟨q,hq⟩ := iy; obtain ⟨r,hr⟩ := inn
   let k := q+r
   refine ⟨1+p+k+k.comp (X+p),?_⟩
   intro x ref d s a m hd hl hv ham hs
   let t := (c.code ref d).exec x s
   obtain ⟨_,rs,ws⟩ := hp x ref d s a m hd hl hv ham hs
   change ∀ j, t.reg j ≤ _ at rs; change t.work ≤ _ at ws
   have vf (j) : t.reg (ref j) ≤ a := ((E.code_spec c x ref d hd s).2.1 _ (hd j)).le.trans (hv j)
   have pam := mono p ham
   have branch (b : E α) {f : Poly} (hb : ELimit b f) (le : ∀ z, f.eval z ≤ k.eval z) :
      let u := (b.code ref d).exec x (t.tick 1)
      u.reg d ≤ (1+p+k+k.comp (X+p)).eval a ∧ (∀ j, u.reg j ≤ m+(1+p+k+k.comp (X+p)).eval a) ∧ u.work ≤ s.work+(1+p+k+k.comp (X+p)).eval m := by
     obtain ⟨o,R,w⟩ := hb x ref d (t.tick 1) a (m+p.eval a) hd hl vf (by omega) rs
     have la := le a; have lm := (le _).trans (mono k (Nat.add_le_add_left pam m))
     change ((b.code ref d).exec x (t.tick 1)).work ≤ t.work+1+_ at w
     dsimp only; simp; refine ⟨by omega,fun j => ?_,by omega⟩; have := R j; omega
   simp only [E.code,P.exec]; split
   · exact branch y hq (by simp [k])
   · exact branch n hr (by simp [k])
end
end Window.Stream.Resources
end

-- WindowEmitter
section
/- Private finite-register tableau producer. Based on the OpenAI API, see LICENSE.openai. -/
namespace Window.Stream
open Compact.Reg OAI.BinPackingGames.Foundations Complexity CookLevin
noncomputable section
theorem emit_work (V : NPVerifier) : ∃ P : Polynomial Nat, ∀ x, ((emitProgram V).exec x S.init).work ≤ P.eval x.length := emit_work_of Resources.all_expr V
end
end Window.Stream
end

-- OAI.Computability.BinPacking.CookLevin.Completeness
section
/- Private redesign of the OpenAI reduction; see LICENSE.openai. -/
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.Completeness
open Window.Stream
noncomputable def verifierReduction (V : NPVerifier) : PolynomialThreeSATReduction V.Accepts where
 reduce := newFormula V
 computation := Compact.Reg.realize (emitProgram V) (newFormula V) formulaBits (emit_work V).choose (fun x => congrArg encodeWords (emit_words V x)) (emit_work V).choose_spec
 correct := verifierPlan_correct V

theorem verifierReduction_finiteAlphabet (V : NPVerifier) : MachineFiniteAlphabet.FiniteAlphabet (verifierReduction V).computation.tm := by
 intro k; change Finite Bool; infer_instance

theorem threeSATReduction (language : List Bool → Prop) (membership : InNP language) :
    ∃ source : PolynomialThreeSATReduction language,
      MachineFiniteAlphabet.FiniteAlphabet source.computation.tm := by
 obtain ⟨V,h⟩ := membership
 exact ⟨⟨_, (verifierReduction V).computation, fun x => (h x).trans ((verifierReduction V).correct x)⟩, verifierReduction_finiteAlphabet V⟩
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.Completeness
end

/- wp-unique-games-conjecture.R1.H1: every NP language reduces in polynomial time, with finite
stack alphabets, to 3-Coloring of n*n adjacency-matrix bit strings.

Route: the finite-stack Cook–Levin reduction `threeSATReduction` (private redesign of the OpenAI
reduction in OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6, see LICENSE.openai),
then the textbook 3SAT → 3-Coloring gadget (palette triangle, variable pairs, two OR-triangles per
clause), emitted by a word-stream program as a padded adjacency matrix whose odd rows/columns are
isolated vertices. -/

namespace Col3
open OAI.BinPackingGames.Foundations

def ind (p q a b : Nat) : Nat := (if p = a then 1 else 0) * (if q = b then 1 else 0)
theorem ind_ne {p q a b : Nat} (h : ind p q a b ≠ 0) : p = a ∧ q = b := by
  unfold ind at h; by_cases h1 : p = a <;> by_cases h2 : q = b <;> simp_all
theorem ind_self (a b : Nat) : ind a b a b = 1 := by simp [ind]

section
variable (w : Nat → Nat)
def lv (j t : Nat) : Nat := 3 + 2 * w (2 + 2*t + 6*j) + (1 - w (3 + 2*t + 6*j))
def bs (j : Nat) : Nat := 3 + 2 * w 0 + 6 * j
def size : Nat := 3 + 2 * w 0 + 6 * w 1
def varCnt (p q i : Nat) : Nat := ind p q (3+2*i) (3+2*i+1) + ind p q (3+2*i) 2 + ind p q (3+2*i+1) 2
def clCnt (p q j : Nat) : Nat :=
  ind p q (lv w j 0) (bs w j) +
  ind p q (lv w j 1) (bs w j+1) +
  ind p q (bs w j) (bs w j+1) +
  ind p q (bs w j+1) (bs w j+2) +
  ind p q (bs w j) (bs w j+2) +
  ind p q (bs w j+2) (bs w j+3) +
  ind p q (lv w j 2) (bs w j+4) +
  ind p q (bs w j+3) (bs w j+4) +
  ind p q (bs w j+4) (bs w j+5) +
  ind p q (bs w j+3) (bs w j+5) +
  ind p q (bs w j+5) (1) +
  ind p q (bs w j+5) (2)
def cnt (p q : Nat) : Nat := ind p q 0 1 + ind p q 1 2 + ind p q 0 2 +
  (∑ i ∈ Finset.range (w 0), varCnt p q i) + ∑ j ∈ Finset.range (w 1), clCnt w p q j
def Col (c : Nat → Fin 3) : Prop := ∀ p q, p < size w → q < size w → cnt w p q ≠ 0 → c p ≠ c q

structure Enc (F : Target.Formula) : Prop where
  v : w 0 = F.variables
  c : w 1 = F.clauses.length
  idx : ∀ j (hj : j < F.clauses.length) t (ht : t < 3),
    w (2 + 2*t + 6*j) = ((F.clauses[j])[t]'ht).variableIndex.val
  sgn : ∀ j (hj : j < F.clauses.length) t (ht : t < 3),
    w (3 + 2*t + 6*j) = if ((F.clauses[j])[t]'ht).positive then 1 else 0
end

theorem other : ∀ x T F B : Fin 3, T ≠ F → F ≠ B → T ≠ B → x ≠ T → x ≠ B → x = F := by decide
theorem gateF : ∀ u v o F : Fin 3, F ≠ u → F ≠ v → u ≠ v → v ≠ o → u ≠ o → o = F := by decide

theorem cnt_var {w : Nat → Nat} {p q i : Nat} (hi : i < w 0) (h : varCnt p q i ≠ 0) : cnt w p q ≠ 0 := by
  have := Finset.single_le_sum (f := varCnt p q) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  unfold cnt; omega
theorem cnt_cl {w : Nat → Nat} {p q j : Nat} (hj : j < w 1) (h : clCnt w p q j ≠ 0) : cnt w p q ≠ 0 := by
  have := Finset.single_le_sum (f := clCnt w p q) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  unfold cnt; omega

theorem sound (w : Nat → Nat) (F : Target.Formula) (hw : Enc w F) (c : Nat → Fin 3) (hc : Col w c) :
    F.Satisfiable := by
  obtain ⟨V, cs⟩ := F
  have hv := hw.v; have hcl := hw.c
  simp only at hv hcl
  have sz : size w = 3 + 2*V + 6*cs.length := by simp [size, hv, hcl]
  have E (p q) (hp : p < 3 + 2*V + 6*cs.length) (hq : q < 3 + 2*V + 6*cs.length) (h : cnt w p q ≠ 0) :
      c p ≠ c q := hc p q (sz ▸ hp) (sz ▸ hq) h
  have e01 : c 0 ≠ c 1 := E 0 1 (by omega) (by omega) (by unfold cnt; rw [ind_self]; omega)
  have e12 : c 1 ≠ c 2 := E 1 2 (by omega) (by omega) (by unfold cnt; rw [ind_self]; omega)
  have e02 : c 0 ≠ c 2 := E 0 2 (by omega) (by omega) (by unfold cnt; rw [ind_self]; omega)
  have vB (i) (hi : i < V) : c (3+2*i) ≠ c 2 :=
    E _ _ (by omega) (by omega) (cnt_var (hv ▸ hi) (by unfold varCnt; rw [ind_self]; omega))
  have vB' (i) (hi : i < V) : c (3+2*i+1) ≠ c 2 :=
    E _ _ (by omega) (by omega) (cnt_var (hv ▸ hi) (by unfold varCnt; rw [ind_self]; omega))
  have vN (i) (hi : i < V) : c (3+2*i) ≠ c (3+2*i+1) :=
    E _ _ (by omega) (by omega) (cnt_var (hv ▸ hi) (by unfold varCnt; rw [ind_self]; omega))
  refine ⟨fun i => decide (c (3+2*i.val) = c 0), fun cl hmem => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hjw : j < w 1 := hcl ▸ hj
  have lvlt (t) (ht : t < 3) : lv w j t < 3 + 2*V + 6*cs.length := by
    have hi := hw.idx j hj t ht; simp only at hi
    have := ((cs[j])[t]'ht).variableIndex.isLt
    unfold lv; rw [hi]; omega
  have blt (k) (hk : k < 6) : bs w j + k < 3 + 2*V + 6*cs.length := by
    have : j + 1 ≤ cs.length := hj
    unfold bs; rw [hv]; omega
  have b0 : bs w j < 3 + 2*V + 6*cs.length := by simpa using blt 0 (by omega)
  have lit (t) (ht : t < 3)
      (hf : ((cs[j])[t]'ht).eval (fun i => decide (c (3+2*i.val) = c 0)) = false) : c (lv w j t) = c 1 := by
    have hi := hw.idx j hj t ht; have hs := hw.sgn j hj t ht
    simp only at hi hs
    have hlt := ((cs[j])[t]'ht).variableIndex.isLt
    unfold lv; rw [hi, hs]
    simp only [Target.Literal.eval] at hf
    revert hf hlt
    generalize ((cs[j])[t]'ht).positive = P
    generalize ((cs[j])[t]'ht).variableIndex.val = i
    intro hlt hf
    have hv1 := vB i hlt; have hv2 := vB' i hlt; have hn := vN i hlt
    cases P <;> simp at hf ⊢
    · exact other _ _ _ _ e01 e12 e02 (fun h => hn (hf.trans h.symm)) hv2
    · exact other _ _ _ _ e01 e12 e02 hf hv1
  by_contra hfalse
  simp only [Target.Clause.eval, Bool.or_eq_true, not_or, Bool.not_eq_true] at hfalse
  obtain ⟨⟨h0, h1⟩, h2⟩ := hfalse
  have l0 : c (lv w j 0) = c 1 := lit 0 (by omega) h0
  have l1 : c (lv w j 1) = c 1 := lit 1 (by omega) h1
  have l2 : c (lv w j 2) = c 1 := lit 2 (by omega) h2
  have ed (p q) (hp : p < 3 + 2*V + 6*cs.length) (hq : q < 3 + 2*V + 6*cs.length) (h : clCnt w p q j ≠ 0) :
      c p ≠ c q := E p q hp hq (cnt_cl hjw h)
  have g1 := gateF (c (bs w j)) (c (bs w j+1)) (c (bs w j+2)) (c 1)
    (by rw [← l0]; exact ed _ _ (lvlt 0 (by omega)) b0 (by unfold clCnt; rw [ind_self]; omega))
    (by rw [← l1]; exact ed _ _ (lvlt 1 (by omega)) (blt 1 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ b0 (blt 1 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ (blt 1 (by omega)) (blt 2 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ b0 (blt 2 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
  have g2 := gateF (c (bs w j+3)) (c (bs w j+4)) (c (bs w j+5)) (c 1)
    (by rw [← g1]; exact ed _ _ (blt 2 (by omega)) (blt 3 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (by rw [← l2]; exact ed _ _ (lvlt 2 (by omega)) (blt 4 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ (blt 3 (by omega)) (blt 4 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ (blt 4 (by omega)) (blt 5 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
    (ed _ _ (blt 3 (by omega)) (blt 5 (by omega)) (by unfold clCnt; rw [ind_self]; omega))
  exact ed _ _ (blt 5 (by omega)) (by omega) (by unfold clCnt; rw [ind_self]; omega) g2

def lc (b : Bool) : Fin 3 := if b then 0 else 1
def gate : Bool → Bool → Fin 3 × Fin 3 × Fin 3
  | false, false => (0, 2, 1) | true, false => (1, 2, 0) | false, true => (2, 1, 0) | true, true => (1, 2, 0)
theorem gadget_ok (x y z : Bool) (h : ((x || y) || z) = true) :
    lc x ≠ (gate x y).1 ∧ lc y ≠ (gate x y).2.1 ∧ (gate x y).1 ≠ (gate x y).2.1 ∧
    (gate x y).2.1 ≠ (gate x y).2.2 ∧ (gate x y).1 ≠ (gate x y).2.2 ∧ (gate x y).2.2 ≠ (gate (x||y) z).1 ∧
    lc z ≠ (gate (x||y) z).2.1 ∧ (gate (x||y) z).1 ≠ (gate (x||y) z).2.1 ∧
    (gate (x||y) z).2.1 ≠ (gate (x||y) z).2.2 ∧ (gate (x||y) z).1 ≠ (gate (x||y) z).2.2 ∧
    (gate (x||y) z).2.2 ≠ 1 ∧ (gate (x||y) z).2.2 ≠ 2 := by
  revert h; cases x <;> cases y <;> cases z <;> decide

section
variable (w : Nat → Nat) (a : Nat → Bool)
def lt (j t : Nat) : Bool := if w (3 + 2*t + 6*j) = 1 then a (w (2 + 2*t + 6*j)) else !a (w (2 + 2*t + 6*j))
def gv (j k : Nat) : Fin 3 :=
  if k = 0 then (gate (lt w a j 0) (lt w a j 1)).1 else if k = 1 then (gate (lt w a j 0) (lt w a j 1)).2.1
  else if k = 2 then (gate (lt w a j 0) (lt w a j 1)).2.2
  else if k = 3 then (gate (lt w a j 0 || lt w a j 1) (lt w a j 2)).1
  else if k = 4 then (gate (lt w a j 0 || lt w a j 1) (lt w a j 2)).2.1
  else (gate (lt w a j 0 || lt w a j 1) (lt w a j 2)).2.2
def col (p : Nat) : Fin 3 :=
  if h : p < 3 then ⟨p, h⟩ else if p < 3 + 2 * w 0 then
    (if (p-3) % 2 = 0 then lc (a ((p-3)/2)) else lc (!a ((p-3)/2)))
  else gv w a ((p - (3 + 2*w 0))/6) ((p - (3 + 2*w 0)) % 6)
theorem col_pos (i) (hi : i < w 0) : col w a (3+2*i) = lc (a i) := by
  unfold col; rw [dif_neg (by omega), if_pos (by omega), if_pos (by omega), show (3+2*i-3)/2 = i by omega]
theorem col_neg (i) (hi : i < w 0) : col w a (3+2*i+1) = lc (!a i) := by
  unfold col; rw [dif_neg (by omega), if_pos (by omega), if_neg (by omega), show (3+2*i+1-3)/2 = i by omega]
theorem col_cl {j} (hj : j < w 1) (k) (hk : k < 6) : col w a (bs w j + k) = gv w a j k := by
  unfold col bs; rw [dif_neg (by omega), if_neg (by omega), show (3+2*w 0+6*j+k-(3+2*w 0))/6 = j by omega,
    show (3+2*w 0+6*j+k-(3+2*w 0)) % 6 = k by omega]
theorem col_lv (x s : Nat) (hx : x < w 0) (hs : s = 0 ∨ s = 1) :
    col w a (3 + 2*x + (1 - s)) = lc (if s = 1 then a x else !a x) := by
  rcases hs with rfl | rfl
  · simpa using col_neg w a x hx
  · simpa using col_pos w a x hx
end

theorem complete (w : Nat → Nat) (F : Target.Formula) (hw : Enc w F) (hs : F.Satisfiable) : ∃ c, Col w c := by
  obtain ⟨V, cs⟩ := F
  obtain ⟨A, hA⟩ := hs
  have hv := hw.v; have hcl := hw.c
  simp only at hv hcl
  let a : Nat → Bool := fun n => if h : n < V then A ⟨n, h⟩ else false
  have hlt (j) (hj : j < cs.length) (t) (ht : t < 3) : lt w a j t = ((cs[j])[t]'ht).eval A := by
    have hi := hw.idx j hj t ht; have hs := hw.sgn j hj t ht; simp only at hi hs
    unfold lt; rw [hi, hs]; unfold Target.Literal.eval
    have := ((cs[j])[t]'ht).variableIndex.isLt
    cases ((cs[j])[t]'ht).positive <;> simp [a, this]
  have hsat (j) (hj : j < cs.length) : ((lt w a j 0 || lt w a j 1) || lt w a j 2) = true := by
    rw [hlt j hj 0 (by omega), hlt j hj 1 (by omega), hlt j hj 2 (by omega)]; exact hA _ (List.getElem_mem hj)
  refine ⟨col w a, fun p q hp hq h => ?_⟩
  have col0 : col w a 0 = 0 := rfl
  have col1 : col w a 1 = 1 := rfl
  have col2 : col w a 2 = 2 := rfl
  unfold cnt at h
  have h5 : ind p q 0 1 ≠ 0 ∨ ind p q 1 2 ≠ 0 ∨ ind p q 0 2 ≠ 0 ∨
      (∑ i ∈ Finset.range (w 0), varCnt p q i) ≠ 0 ∨ (∑ j ∈ Finset.range (w 1), clCnt w p q j) ≠ 0 := by omega
  rcases h5 with h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col0, col1]; decide
  · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col1, col2]; decide
  · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col0, col2]; decide
  · obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_range] at hi
    unfold varCnt at h
    have h3 : ind p q (3+2*i) (3+2*i+1) ≠ 0 ∨ ind p q (3+2*i) 2 ≠ 0 ∨ ind p q (3+2*i+1) 2 ≠ 0 := by omega
    rcases h3 with h | h | h <;> obtain ⟨rfl, rfl⟩ := ind_ne h
    · rw [col_pos w a i hi, col_neg w a i hi]; cases a i <;> decide
    · rw [col_pos w a i hi, col2]; cases a i <;> decide
    · rw [col_neg w a i hi, col2]; cases a i <;> decide
  · obtain ⟨j, hjw, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_range] at hjw
    have hj : j < cs.length := hcl ▸ hjw
    have G := gadget_ok _ _ _ (hsat j hj)
    have col_lit (t) (ht : t < 3) : col w a (lv w j t) = lc (lt w a j t) := by
      have hi := hw.idx j hj t ht; have hs := hw.sgn j hj t ht; simp only at hi hs
      have hx : w (2 + 2*t + 6*j) < w 0 := by rw [hi, hv]; exact ((cs[j])[t]'ht).variableIndex.isLt
      unfold lv lt
      exact col_lv w a _ _ hx (by rw [hs]; split <;> simp)
    have col_b0 : col w a (bs w j) = gv w a j 0 := by simpa using col_cl w a hjw 0 (by omega)
    unfold clCnt at h
    have h12 : ind p q (lv w j 0) (bs w j) ≠ 0 ∨ ind p q (lv w j 1) (bs w j+1) ≠ 0 ∨ ind p q (bs w j) (bs w j+1) ≠ 0 ∨ ind p q (bs w j+1) (bs w j+2) ≠ 0 ∨ ind p q (bs w j) (bs w j+2) ≠ 0 ∨ ind p q (bs w j+2) (bs w j+3) ≠ 0 ∨ ind p q (lv w j 2) (bs w j+4) ≠ 0 ∨ ind p q (bs w j+3) (bs w j+4) ≠ 0 ∨ ind p q (bs w j+4) (bs w j+5) ≠ 0 ∨ ind p q (bs w j+3) (bs w j+5) ≠ 0 ∨ ind p q (bs w j+5) (1) ≠ 0 ∨ ind p q (bs w j+5) (2) ≠ 0 := by omega
    rcases h12 with h|h|h|h|h|h|h|h|h|h|h|h
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_lit 0 (by omega), col_b0]; exact G.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_lit 1 (by omega), col_cl w a hjw 1 (by omega)]; exact G.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_b0, col_cl w a hjw 1 (by omega)]; exact G.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 1 (by omega), col_cl w a hjw 2 (by omega)]; exact G.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_b0, col_cl w a hjw 2 (by omega)]; exact G.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 2 (by omega), col_cl w a hjw 3 (by omega)]; exact G.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_lit 2 (by omega), col_cl w a hjw 4 (by omega)]; exact G.2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 3 (by omega), col_cl w a hjw 4 (by omega)]; exact G.2.2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 4 (by omega), col_cl w a hjw 5 (by omega)]; exact G.2.2.2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 3 (by omega), col_cl w a hjw 5 (by omega)]; exact G.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 5 (by omega), col1]; exact G.2.2.2.2.2.2.2.2.2.2.1
    · obtain ⟨rfl, rfl⟩ := ind_ne h; rw [col_cl w a hjw 5 (by omega), col2]; exact G.2.2.2.2.2.2.2.2.2.2.2

/-! ### The padded adjacency matrix -/

theorem len_flat {α : Type} (L : Nat → List α) (k : Nat) (hL : ∀ p, (L p).length = k) :
    ∀ n, ((List.range n).flatMap L).length = n * k
  | 0 => by simp
  | n+1 => by rw [List.range_succ, List.flatMap_append, List.length_append, len_flat L k hL n]; simp [hL, Nat.succ_mul]

theorem getD_flat {α : Type} (L : Nat → List α) (k : Nat) (hL : ∀ p, (L p).length = k) (d : α) :
    ∀ n p r, p < n → r < k → ((List.range n).flatMap L).getD (p*k + r) d = (L p).getD r d
  | 0, _, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | n+1, p, r, hp, hr => by
    rw [List.range_succ, List.flatMap_append]
    have hl := len_flat L k hL n
    by_cases h : p < n
    · have : (p+1)*k ≤ n*k := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      rw [List.getD_append _ _ _ _ (by omega), getD_flat L k hL d n p r h hr]
    · have hpn : p = n := by omega
      subst hpn
      rw [List.getD_append_right _ _ _ _ (by omega), hl, show p*k + r - p*k = r by omega]
      simp

section
variable (w : Nat → Nat)
def pair (p q : Nat) : List Bool := if cnt w p q ≠ 0 then [true, false] else [false, false]
def row (p : Nat) : List Bool :=
  (List.range (size w)).flatMap (pair w p) ++ (List.range (2 * size w)).flatMap (fun _ => [false])
def bits : List Bool := (List.range (size w)).flatMap (row w)

theorem pair_len (p q) : (pair w p q).length = 2 := by unfold pair; split <;> rfl
theorem row_len (p) : (row w p).length = 2 * (2 * size w) := by
  unfold row; rw [List.length_append, len_flat _ 2 (pair_len w p), len_flat (fun _ => [false]) 1 (fun _ => rfl)]; ring
theorem bits_len : (bits w).length = (2 * size w) * (2 * size w) := by
  unfold bits; rw [len_flat _ _ (row_len w)]; ring

theorem entry (i j) (hi : i < 2 * size w) (hj : j < 2 * size w) :
    (bits w).getD (i * (2 * size w) + j) false = true ↔ (i % 2 = 0 ∧ j % 2 = 0 ∧ cnt w (i/2) (j/2) ≠ 0) := by
  have e : i * (2 * size w) + j = (i/2) * (2 * (2 * size w)) + ((i%2) * (2 * size w) + j) := by
    conv_lhs => rw [← Nat.div_add_mod i 2]
    ring
  have hr : (i%2) * (2 * size w) + j < 2 * (2 * size w) := by
    have : i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : (i%2) * (2 * size w) ≤ 1 * (2 * size w) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold bits
  rw [e, getD_flat _ _ (row_len w) _ _ _ _ (by omega) hr]
  unfold row
  have hl := len_flat (pair w (i/2)) 2 (pair_len w _) (size w)
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [h, Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]
    have ej : j = (j/2) * 2 + j % 2 := by omega
    have := getD_flat (pair w (i/2)) 2 (pair_len w _) false (size w) (j/2) (j%2) (by omega) (Nat.mod_lt _ (by norm_num))
    rw [← ej] at this
    rw [this]; clear this ej
    unfold pair
    rcases Nat.mod_two_eq_zero_or_one j with h' | h' <;> simp only [h'] <;> split <;> simp_all
  · rw [h, Nat.one_mul, List.getD_append_right _ _ _ _ (by omega), hl, show 2 * size w + j - size w * 2 = j by omega]
    have := getD_flat (fun _ : Nat => [false]) 1 (fun _ => rfl) false (2 * size w) j 0 (by omega) (by omega)
    simp only [Nat.mul_one, Nat.add_zero] at this
    rw [this]; simp [h]

theorem colorable_iff : (∃ (n : ℕ) (c : Fin n → Fin 3), (bits w).length = n * n ∧
    ∀ i j : Fin n, (bits w).getD (i.val * n + j.val) false = true → c i ≠ c j) ↔ ∃ c, Col w c := by
  constructor
  · rintro ⟨n, c, hl, hc⟩
    rw [bits_len] at hl
    have hn : n = 2 * size w := (Nat.mul_self_inj.mp hl).symm
    subst hn
    refine ⟨fun p => if h : 2*p < 2 * size w then c ⟨2*p, h⟩ else 0, fun p q hp hq hpq => ?_⟩
    dsimp only
    rw [dif_pos (by omega), dif_pos (by omega)]
    apply hc
    rw [entry w _ _ (by simp; omega) (by simp; omega)]
    simp only
    refine ⟨by omega, by omega, ?_⟩
    rwa [show 2*p/2 = p by omega, show 2*q/2 = q by omega]
  · rintro ⟨c, hc⟩
    refine ⟨2 * size w, fun i => c (i.val/2), bits_len w, fun i j h => ?_⟩
    rw [entry w _ _ i.2 j.2] at h
    exact hc _ _ (by have := i.2; omega) (by have := j.2; omega) h.2.2
end

/-! ### The word-stream program -/
open Compact.WS

section
variable {α : Type}
def cE (n : Nat) : E α := .const n
def wE (k : E α) : E α := E.wordE k
def ad (a b : E α) : E α := .bin .add a b
def mu (a b : E α) : E α := .bin .mul a b
def su (a b : E α) : E α := .bin .sub a b
def indE (p q a b : E α) : E α := mu (E.eqE p a) (E.eqE q b)
def lvE (j : E α) (t : Nat) : E α :=
  ad (ad (cE 3) (mu (cE 2) (wE (ad (cE (2+2*t)) (mu (cE 6) j))))) (su (cE 1) (wE (ad (cE (3+2*t)) (mu (cE 6) j))))
def bsE (j : E α) : E α := ad (ad (cE 3) (mu (cE 2) (wE (cE 0)))) (mu (cE 6) j)
def sizeE : E α := ad (ad (cE 3) (mu (cE 2) (wE (cE 0)))) (mu (cE 6) (wE (cE 1)))
def varE (p q i : E α) : E α :=
  ad (ad (indE p q (ad (cE 3) (mu (cE 2) i)) (ad (ad (cE 3) (mu (cE 2) i)) (cE 1)))
    (indE p q (ad (cE 3) (mu (cE 2) i)) (cE 2))) (indE p q (ad (ad (cE 3) (mu (cE 2) i)) (cE 1)) (cE 2))
def clE (p q j : E α) : E α :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (indE p q (lvE j 0) (bsE j)) (indE p q (lvE j 1) (ad (bsE j) (cE 1)))) (indE p q (bsE j) (ad (bsE j) (cE 1)))) (indE p q (ad (bsE j) (cE 1)) (ad (bsE j) (cE 2)))) (indE p q (bsE j) (ad (bsE j) (cE 2)))) (indE p q (ad (bsE j) (cE 2)) (ad (bsE j) (cE 3)))) (indE p q (lvE j 2) (ad (bsE j) (cE 4)))) (indE p q (ad (bsE j) (cE 3)) (ad (bsE j) (cE 4)))) (indE p q (ad (bsE j) (cE 4)) (ad (bsE j) (cE 5)))) (indE p q (ad (bsE j) (cE 3)) (ad (bsE j) (cE 5)))) (indE p q (ad (bsE j) (cE 5)) (cE 1))) (indE p q (ad (bsE j) (cE 5)) (cE 2))
def cntE (p q : E α) : E α :=
  ad (ad (ad (ad (indE p q (cE 0) (cE 1)) (indE p q (cE 1) (cE 2))) (indE p q (cE 0) (cE 2)))
    (.sum (wE (cE 0)) (varE (p.rename some) (q.rename some) (.var none))))
    (.sum (wE (cE 1)) (clE (p.rename some) (q.rename some) (.var none)))

theorem val_size (x : List Bool) (v : α → Nat) : (sizeE : E α).val x v = size (cntW x) := by
  simp only [sizeE, ad, mu, cE, wE, E.val, val_wordE]; rfl

theorem val_cnt (p q : E α) (x : List Bool) (v : α → Nat) :
    (cntE p q).val x v = cnt (cntW x) (p.val x v) (q.val x v) := by
  simp only [cntE, clE, varE, indE, lvE, bsE, ad, mu, su, cE, wE, E.val, val_wordE, E.val_rename, E.val_eqE]
  rfl
end

def rowW : W (Option Empty) :=
  .cat (.range sizeE (.guard (cntE (.var (some none)) (.var none)) (.word (cE 1)) (.cat (.word (cE 0)) (.word (cE 0)))))
    (.range (mu (cE 2) sizeE) (.word (cE 0)))
def prog : W Empty := .range sizeE rowW

theorem ug_append (a b : List Nat) : ugWords (a ++ b) = ugWords a ++ ugWords b := by
  induction a with
  | nil => rfl
  | cons x xs ih => change _ ++ ugWords (xs ++ b) = (_ ++ ugWords xs) ++ _; rw [ih, List.append_assoc]
theorem ug_flat {β : Type} (l : List β) (f : β → List Nat) : ugWords (l.flatMap f) = l.flatMap (fun b => ugWords (f b)) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ug_append, ih]

theorem prog_ok (x : List Bool) : ugWords (prog.eval x Empty.elim) = bits (cntW x) := by
  simp only [prog, rowW, W.eval, val_size, val_cnt, E.val, mu, cE, Op.eval, ug_flat, ug_append]
  unfold bits row pair
  congr 1; funext p; congr 1
  congr 1; funext q
  by_cases hc : cnt (cntW x) p q = 0 <;>
    simp only [Option.elim, hc, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> rfl

/-! ### Assembly -/
open OAI.BinPackingGames.Foundations.Complexity

noncomputable def g (F : Target.Formula) : List Bool := ugWords (prog.eval (formulaBits F) Empty.elim)
noncomputable def machine : Turing.TM2ComputableInPolyTime formulaBits id g :=
  ofW prog formulaBits id g (fun _ => rfl)
theorem finite (k) : Finite (machine.tm.Γ k) := inferInstanceAs (Finite Bool)

theorem flat6 {n : Nat} : ∀ (cs : List (Target.Clause n)) (j o : Nat) (hj : j < cs.length), o < 6 →
    (cs.flatMap clauseWords).getD (6*j+o) 0 = (clauseWords cs[j]).getD o 0
  | [], _, _, h, _ => by simp at h
  | c :: cs, 0, o, _, ho => by
    have hl : (clauseWords c).length = 6 := by simp [clauseWords, literalWords]
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    rfl
  | c :: cs, j+1, o, h, ho => by
    have hl : (clauseWords c).length = 6 := by simp [clauseWords, literalWords]
    simp only [List.flatMap_cons]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
      show 6*(j+1)+o-6 = 6*j+o by omega, ← List.getD_eq_getElem?_getD,
      flat6 cs j o (by simp at h; omega) ho]
    rfl

theorem enc (F : Target.Formula) : Enc (cntW (formulaBits F)) F := by
  have hw (k) : cntW (formulaBits F) k = (formulaWords F).getD k 0 := by
    show cntW (bpWords _) k = _
    rw [bp_ug, cntW_words]
  obtain ⟨V, cs⟩ := F
  have six (j o) (hj : j < cs.length) (ho : o < 6) :
      cntW (formulaBits ⟨V, cs⟩) (o + 2 + 6*j) = (clauseWords cs[j]).getD o 0 := by
    rw [hw, show o + 2 + 6*j = 6*j+o+2 by omega]
    simp only [formulaWords, List.cons_append, List.getD_cons_succ]
    exact flat6 cs j o hj ho
  refine ⟨by rw [hw]; rfl, by rw [hw]; simp [formulaWords], fun j hj t ht => ?_, fun j hj t ht => ?_⟩
  · rw [show 2 + 2*t + 6*j = 2*t + 2 + 6*j by omega, six j _ hj (by omega)]
    interval_cases t <;> simp [clauseWords, literalWords]
  · rw [show 3 + 2*t + 6*j = (2*t+1) + 2 + 6*j by omega, six j _ hj (by omega)]
    interval_cases t <;> simp [clauseWords, literalWords]

theorem g_iff (F : Target.Formula) : (∃ (n : ℕ) (c : Fin n → Fin 3), (g F).length = n * n ∧
    ∀ i j : Fin n, (g F).getD (i.val * n + j.val) false = true → c i ≠ c j) ↔ F.Satisfiable := by
  rw [g, prog_ok]
  exact (colorable_iff _).trans ⟨fun ⟨c, h⟩ => sound _ F (enc F) c h, fun h => complete _ F (enc F) h⟩

theorem toOAI {L : List Bool → Prop} (h : OMA.S_wp_unique_games_conjecture.InNP L) : CookLevin.InNP L := by
  obtain ⟨p, V, ⟨c, hc⟩, hL⟩ := h
  exact ⟨⟨p, V, c, fun k => @Fintype.ofFinite _ (hc k)⟩, hL⟩
end Col3

open OMA.S_wp_unique_games_conjecture OMA.R_wp_unique_games_conjecture_R1 in
theorem leaf_main : OMA.R_wp_unique_games_conjecture_R1.H1 := by
  intro L hL
  obtain ⟨R, hfin⟩ :=
    OAI.BinPackingGames.Foundations.Complexity.CookLevin.Completeness.threeSATReduction L (Col3.toOAI hL)
  refine ⟨Col3.g ∘ R.reduce, polyTime_comp ⟨R.computation, hfin⟩ ⟨Col3.machine, Col3.finite⟩, fun x => ?_⟩
  exact (R.correct x).trans (Col3.g_iff (R.reduce x)).symm
end OMAProof.Leaf_R1_H1

-- ===== merged leaf proof wp-unique-games-conjecture.R1.H2.R1.H2 (3-Coloring to binary 3SAT), inherited =====
/- Proof of the square-matrix 3-coloring to canonical binary 3SAT reduction.
Includes code adapted from OpenAI/math commit 3344da59991ed94f9ba711217b29c1d760badfa6
(The Unique Games Theorem / bin-packing Cook-Levin development), used under the Apache License 2.0. -/
-- Compact
section
namespace Compact
open Turing
variable {K : Type} [DecidableEq K]
abbrev Store (K : Type) := K → List Bool
inductive Cmd (K : Type) where
 | push (k : K) (b : Bool)
 | pop (k : K)
 | seq (p q : Cmd K)
 | test (k : K) (f : Option Bool → Bool) (p q : Cmd K)
 | loop (k : K) (f : Option Bool → Bool) (p : Cmd K)
namespace Cmd
inductive Run : Cmd K → Store K → Store K → Nat → Type where
 | push : Run (.push k b) s (Function.update s k (b :: s k)) 1
 | pop : Run (.pop k) s (Function.update s k (s k).tail) 1
 | seq : Run p s t n → Run q t u m → Run (.seq p q) s u (m+n)
 | yes : f (s k).head? = true → Run p s t n → Run (.test k f p q) s t (n+1)
 | no : f (s k).head? = false → Run q s t n → Run (.test k f p q) s t (n+1)
 | stop : f (s k).head? = false → Run (.loop k f p) s s 1
 | more : f (s k).head? = true → Run p s t n → Run (.loop k f p) t u m → Run (.loop k f p) s u (m+n+1)

def Lab : Cmd K → Type
 | .push .. | .pop .. => Unit
 | .seq p q => Lab p ⊕ Lab q
 | .test _ _ p q => Option (Lab p ⊕ Lab q)
 | .loop _ _ p => Option (Lab p)
noncomputable instance fintypeLab (p : Cmd K) : Fintype p.Lab := by
 induction p <;> dsimp [Lab] <;> infer_instance

def entry : (p : Cmd K) → p.Lab
 | .push .. | .pop .. => ()
 | .seq p _ => .inl p.entry
 | .test .. | .loop .. => none
abbrev St (L : Type) := TM2.Stmt (fun _ : K => Bool) L Bool
private def jump {L : Type} : Option L → St (K := K) L
 | none => .halt
 | some l => .goto (fun _ => l)
private def condAt {L : Type} (k : K) (f : Option Bool → Bool) (yes no : Option L) : St (K := K) L :=
 .peek k (fun _ b => f b) (.branch id (.load (fun _ => false) (jump yes)) (.load (fun _ => false) (jump no)))

def code {L : Type} : (p : Cmd K) → (p.Lab → L) → Option L → p.Lab → St (K := K) L
 | .push k b, _, out, _ => .push k (fun _ => b) (jump out)
 | .pop k, _, out, _ => .pop k (fun s _ => s) (jump out)
 | .seq p q, e, out, .inl i => code p (e ∘ Sum.inl) (some (e (.inr q.entry))) i
 | .seq _ q, e, out, .inr i => code q (e ∘ Sum.inr) out i
 | .test k f p q, e, _, none => condAt k f (some (e (some (.inl p.entry)))) (some (e (some (.inr q.entry))))
 | .test _ _ p _, e, out, some (.inl i) => code p (fun i => e (some (.inl i))) out i
 | .test _ _ _ q, e, out, some (.inr i) => code q (fun i => e (some (.inr i))) out i
 | .loop k f p, e, out, none => condAt k f (some (e (some p.entry))) out
 | .loop _ _ p, e, _, some i => code p (fun i => e (some i)) (some (e none)) i

private theorem jump_step {L : Type} (o : Option L) (s : Store K) : TM2.stepAux (jump o) false s = ⟨o,false,s⟩ := by cases o <;> rfl
private theorem cond_step {L : Type} (a b : Option L) (s : Store K) (k : K) (f : Option Bool → Bool) :
 TM2.stepAux (condAt k f a b) false s = ⟨if f (s k).head? then a else b,false,s⟩ := by
 cases h : f (s k).head? <;> simp [condAt,TM2.stepAux,h,jump_step]
private def once {L : Type} (M : L → St (K := K) L) {a b : TM2.Cfg (fun _ : K => Bool) L Bool} (h : TM2.step M a = some b) : StateTransition.EvalsToInTime (TM2.step M) a (some b) 1 := ⟨⟨1,h⟩,le_rfl⟩

private abbrev Cfg (K L : Type) := TM2.Cfg (fun _ : K => Bool) L Bool
private def cf {L : Type} (l : Option L) (s : Store K) : Cfg K L := ⟨l,false,s⟩
noncomputable def Run.sound {p : Cmd K} {s t : Store K} {n : Nat} (r : Run p s t n) {L : Type} (M : L → St (K := K) L) (e : p.Lab → L) (o : Option L) (h : ∀ i, M (e i) = p.code e o i) : StateTransition.EvalsToInTime (TM2.step M) (cf (some (e p.entry)) s) (some (cf o t)) n := by
 induction r generalizing o with
 | push | pop => apply once; simp only [cf,TM2.step,h,code,TM2.stepAux,jump_step]
 | seq _ _ ih jh => exact StateTransition.EvalsToInTime.trans _ _ _ _ _ _ (ih (e ∘ Sum.inl) _ (fun i => h (.inl i))) (jh (e ∘ Sum.inr) o (fun i => h (.inr i)))
 | yes hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inl i))) o (fun i => h (some (.inl i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | no hit _ ih =>
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (ih (fun i => e (some (.inr i))) o (fun i => h (some (.inr i))))
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | stop hit => apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]
 | more hit _ _ ih jh =>
   have body := ih (fun i => e (some i)) (some (e none)) (fun i => h (some i))
   have rest := jh e o h
   apply StateTransition.EvalsToInTime.trans _ 1 _ _ _ _ _ (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ body rest)
   apply once; simp only [cf,TM2.step,entry,Option.some.injEq]; rw [h none]; simp [code,cond_step,hit]

noncomputable def machine [Fintype K] (p : Cmd K) (i o : K) : FinTM2 where
 K := K
 k₀ := i
 k₁ := o
 Γ := fun _ => Bool
 Λ := p.Lab
 main := p.entry
 σ := Bool
 initialState := false
 m := p.code id none

def singleStack (k : K) (xs : List Bool) : Store K := fun j => if j = k then xs else []
noncomputable def realizes [Fintype K] (p : Cmd K) (i o : K) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (time : Polynomial Nat)
 (runs : ∀ a, Σ n, Run p (singleStack i (ea a)) (singleStack o (eb (f a))) n ×' (n ≤ time.eval (ea a).length)) : TM2ComputableInPolyTime ea eb f where
 tm := machine p i o
 inputAlphabet := Equiv.refl _
 outputAlphabet := Equiv.refl _
 time := time
 outputsFun a := by
   obtain ⟨n,r,hn⟩ := runs a
   have ex := r.sound (p.code id none) id none (fun _ => rfl)
   have start : initList (machine p i o) (ea a) = cf (some p.entry) (singleStack i (ea a)) := by
     rfl
   have done : haltList (machine p i o) (eb (f a)) = cf (none : Option p.Lab) (singleStack o (eb (f a))) := by
     rfl
   change StateTransition.EvalsToInTime _ (initList (machine p i o) ((ea a).map id)) (some (haltList (machine p i o) ((eb (f a)).map id))) _
   erw [show ((ea a).map (id : Bool → Bool)) = ea a from List.map_id _, show ((eb (f a)).map (id : Bool → Bool)) = eb (f a) from List.map_id _,start,done]
   exact ⟨ex.toEvalsTo,ex.steps_le_m.trans hn⟩
end Cmd
end Compact
end

-- Countdown
section
namespace Compact.Reg
open Compact.Cmd
variable {J S : Type} [DecidableEq J]
-- Loop counter is snapshotted before entry; the body preserves this counter.
-- 'repr n s' includes all live outer counters and the caller's frame.
noncomputable def countdown (k : J) (body : Cmd J) (step : S → S) (work : S → Nat)
 (repr : Nat → S → Store J) (C : Nat) (hC : 2 ≤ C)
 (count : ∀ n s, repr n s k = List.replicate n true)
 (frame : ∀ n s, Function.update (repr (n+1) s) k (List.replicate n true) = repr n s)
 (iter : ∀ n s, Σ m, Run body (repr n s) (repr n (step s)) m ×' (work s*C+m+2 ≤ work (step s)*C))
 (n : Nat) (s : S) : Σ m, Run (.loop k Option.isSome (.seq (.pop k) body)) (repr n s) (repr 0 (step^[n] s)) m ×' (work s*C+m ≤ work (step^[n] s)*C+1) := by
 induction n generalizing s with
 | zero => exact ⟨1,Run.stop (by simp [count]),by simp⟩
 | succ n ih =>
   have pop : Run (.pop k) (repr (n+1) s) (repr n s) 1 := by
     have h := Run.pop (k := k) (s := repr (n+1) s)
     simpa [count,List.replicate_succ,frame] using h
   obtain ⟨a,ra,ha⟩ := iter n s
   obtain ⟨b,rb,hb⟩ := ih (step s)
   refine ⟨_,Run.more (by simp [count,List.replicate_succ]) (Run.seq pop ra) rb,?_⟩
   rw [Function.iterate_succ_apply]; omega
end Compact.Reg
end

-- Registers
section
namespace Compact.Reg
inductive P (K : Type) where
 | zero (r : K) | inc (r : K) | dec (r : K) | len (r : K) | read (dst idx : K) | emit (r : K)
 | seq (a b : P K) | branch (r : K) (yes no : P K) | repeatN (r : K) (body : P K)
structure S (K : Type) where
 reg : K → Nat
 words : List Nat
 work : Nat
namespace S
def init : S K := ⟨fun _ => 0, [], 0⟩
def tick (s : S K) (n : Nat) : S K := {s with work := s.work+n}
def put [DecidableEq K] (s : S K) (r : K) (v cost : Nat) : S K := ⟨Function.update s.reg r v,s.words,s.work+cost⟩
end S
variable {K : Type} [DecidableEq K]
def P.exec (x : List Bool) : P K → S K → S K
 | .zero r,s => s.put r 0 (1+s.reg r)
 | .inc r,s => s.put r (s.reg r+1) 1
 | .dec r,s => s.put r (s.reg r-1) 1
 | .len r,s => s.put r x.length (1+s.reg r+x.length)
 | .read d i,s => s.put d (if x[s.reg i]?.getD false then 1 else 0) (1+s.reg d+s.reg i+x.length)
 | .emit r,s => ⟨s.reg,s.words++[s.reg r],s.work+(1+s.reg r)⟩
 | .seq a b,s => b.exec x (a.exec x s)
 | .branch r a b,s => if s.reg r ≠ 0 then a.exec x (s.tick 1) else b.exec x (s.tick 1)
 | .repeatN r b,s => (fun t => (b.exec x t).tick 1)^[s.reg r] (s.tick (1+s.reg r))
end Compact.Reg
end

-- RegCompiler
section
namespace Compact.Reg
open Cmd
variable {K J : Type} [DecidableEq K] [DecidableEq J]
-- The counter bank holds snapshots of outer loops. A program at level d
-- may use slots < d, provided those slots are initially empty.
abbrev Bank (N : Nat) := Fin N → Nat
structure Layout (K J : Type) [DecidableEq K] [DecidableEq J] (N : Nat) where
 C : Nat
 scale : 2 ≤ C
 reg : K → J
 slot : Fin N → J
 repr : List Bool → Bank N → S K → Store J
 headR : ∀ x f s k, repr x f s (reg k) = List.replicate (s.reg k) true
 headL : ∀ x f s i, repr x f s (slot i) = List.replicate (f i) true
 updateL : ∀ x f s i n, Function.update (repr x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s
 tick : ∀ x f s n, repr x f (s.tick n) = repr x f s
 snapshot : Fin N → K → Cmd J
 snapRun : ∀ x f s i k, f i = 0 → Σ n, Run (snapshot i k) (repr x f s) (repr x (Function.update f i (s.reg k)) s) n ×' (n+1 ≤ (1+s.reg k)*C)
structure Sim {N : Nat} (L : Layout K J N) (d : Nat) (p : P K) where
 code : Cmd J
 sound : ∀ x f s, (∀ i : Fin N, i.val < d → f i = 0) → Σ n, Run code (L.repr x f s) (L.repr x f (p.exec x s)) n ×' (s.work*L.C+n ≤ (p.exec x s).work*L.C)
namespace Sim
variable {N d : Nat} {L : Layout K J N} {a b : P K}
def seq (A : Sim L d a) (B : Sim L d b) : Sim L d (.seq a b) where
 code := .seq A.code B.code
 sound x f s h := by
   obtain ⟨n,r,u⟩ := A.sound x f s h
   obtain ⟨m,t,v⟩ := B.sound x f _ h
   exact ⟨_,Run.seq r t,by change _ ≤ (b.exec x (a.exec x s)).work*L.C; omega⟩
def branch (k : K) (A : Sim L d a) (B : Sim L d b) : Sim L d (.branch k a b) where
 code := .test (L.reg k) Option.isSome A.code B.code
 sound x f s h := by
   have C := L.scale
   by_cases hk : s.reg k = 0
   · obtain ⟨m,t,v⟩ := B.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_true_eq_false,if_false]
     exact ⟨_,Run.no (by simp [L.headR,hk]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
   · obtain ⟨m,t,v⟩ := A.sound x f (s.tick 1) h
     rw [L.tick] at t
     simp only [P.exec,hk,ne_eq,not_false_eq_true,if_true]
     exact ⟨_,Run.yes (by obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [L.headR,hz,List.replicate_succ]) t,by change (s.work+1)*L.C+m ≤ _ at v; rw [Nat.add_mul,one_mul] at v; omega⟩
noncomputable def repeatN (k : K) (hd : d < N) (B : Sim L d b) : Sim L (d+1) (.repeatN k b) where
 code := .seq (L.snapshot ⟨d,hd⟩ k) (.loop (L.slot ⟨d,hd⟩) Option.isSome (.seq (.pop (L.slot ⟨d,hd⟩)) B.code))
 sound x f s h := by
   let i : Fin N := ⟨d,hd⟩
   let R := fun n t => L.repr x (Function.update f i n) t
   let step := fun t => (b.exec x t).tick 1
   have hi : f i = 0 := h i (by simp [i])
   have upd0 : Function.update f i 0 = f := by rw [← hi,Function.update_eq_self]
   have iter n t : Σ m, Run B.code (R n t) (R n (step t)) m ×' (t.work*L.C+m+2 ≤ (step t).work*L.C) := by
     obtain ⟨m,r,v⟩ := B.sound x (Function.update f i n) t (by intro j hj; rw [Function.update_of_ne (show j ≠ i by intro e; subst j; exact (Nat.lt_irrefl d) hj)]; exact h j (by omega))
     have C := L.scale
     exact ⟨m,by simpa [R,step,L.tick] using r,by simp only [step,S.tick,Nat.add_mul,one_mul]; omega⟩
   let s' := s.tick (1+s.reg k)
   obtain ⟨m,r,hm⟩ := countdown (L.slot i) B.code step S.work R L.C L.scale (by simp [R,L.headL]) (by simp [R,L.updateL,Function.update_idem]) iter (s.reg k) s'
   obtain ⟨n,t,hn⟩ := L.snapRun x f s i k hi
   simp only [R,s',L.tick,upd0] at r
   refine ⟨_,Run.seq t r,?_⟩
   change _ ≤ (step^[s.reg k] s').work*L.C
   simp only [s',S.tick,Nat.add_mul] at hm hn ⊢
   omega
end Sim
structure Base {N : Nat} (L : Layout K J N) where
 zero : ∀ d k, Sim L d (.zero k)
 inc : ∀ d k, Sim L d (.inc k)
 dec : ∀ d k, Sim L d (.dec k)
 len : ∀ d k, Sim L d (.len k)
 read : ∀ d k i, Sim L d (.read k i)
 emit : ∀ d k, Sim L d (.emit k)
def P.depth : P K → Nat
 | .seq a b | .branch _ a b => max a.depth b.depth
 | .repeatN _ b => b.depth + 1
 | _ => 0
noncomputable def compile {N : Nat} {L : Layout K J N} (B : Base L) (p : P K) : ∀ d, p.depth ≤ d → d ≤ N → Sim L d p := by
 induction p with
 | zero k => exact fun d _ _ => B.zero d k
 | inc k => exact fun d _ _ => B.inc d k
 | dec k => exact fun d _ _ => B.dec d k
 | len k => exact fun d _ _ => B.len d k
 | read k i => exact fun d _ _ => B.read d k i
 | emit k => exact fun d _ _ => B.emit d k
 | seq a b A B => exact fun d h H => (A d ((le_max_left ..).trans h) H).seq (B d ((le_max_right ..).trans h) H)
 | branch k a b A B => exact fun d h H => Sim.branch k (A d ((le_max_left ..).trans h) H) (B d ((le_max_right ..).trans h) H)
 | repeatN k b B =>
   rintro (_|d) h H <;> simp only [P.depth] at h
   · omega
   · exact Sim.repeatN k (by omega) (B d (by omega) (by omega))
end Compact.Reg
end

-- OAI.Computability.BinPacking.Model
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

noncomputable section

namespace BinPackingGames.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

end BinPackingGames.Foundations.Complexity

namespace BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

open Turing

def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end BinPackingGames.Foundations.Complexity.MachineFiniteAlphabet

namespace BinPackingGames.Foundations.Complexity.CookLevin

def pairBits (input : List Bool × List Bool) : List Bool :=
  encodeWord input.1.length ++ input.1 ++ input.2

structure NPVerifier where
  witnessBound : Polynomial Nat
  verify : (List Bool × List Bool) → Bool
  computation : Turing.TM2ComputableInPolyTime pairBits (fun bit => [bit]) verify
  finiteAlphabet : (k : computation.tm.K) → Fintype (computation.tm.Γ k)

def NPVerifier.Accepts (verifier : NPVerifier) (input : List Bool) : Prop :=
  ∃ witness : List Bool,
    witness.length ≤ verifier.witnessBound.eval input.length ∧
    verifier.verify (input, witness) = true

def InNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : NPVerifier, ∀ input, language input ↔ verifier.Accepts input

end BinPackingGames.Foundations.Complexity.CookLevin

end
end OAI
end

-- OAI.Computability.BinPacking.Reductions.Target
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Target

structure Literal («variables» : Nat) where
  variableIndex : Fin «variables»
  positive : Bool
  deriving DecidableEq

def Literal.eval {n : Nat} (literal : Literal n) (assignment : Fin n → Bool) : Bool :=
  if literal.positive then assignment literal.variableIndex else !(assignment literal.variableIndex)

abbrev Clause («variables» : Nat) := Vector (Literal «variables») 3

def Clause.eval {n : Nat} (clause : Clause n) (assignment : Fin n → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

structure Formula where
  «variables» : Nat
  clauses : List (Clause «variables»)

def Formula.Satisfiable (formula : Formula) : Prop :=
  ∃ assignment : Fin formula.variables → Bool,
    ∀ clause ∈ formula.clauses, clause.eval assignment = true

end BinPackingGames.Foundations.Target
end OAI
end

-- OAI.Computability.BinPacking.Computation.Machine
section
/- Adapted from OpenAI/openai math, 3344da59991ed94f9ba711217b29c1d760badfa6. See LICENSE.openai. -/

namespace OAI

namespace BinPackingGames.Foundations.Complexity

section

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

open Target

def literalWords {n : Nat} (literal : Literal n) : List Nat :=
  [literal.variableIndex.val, if literal.positive then 1 else 0]

def clauseWords {n : Nat} (clause : Clause n) : List Nat :=
  literalWords clause[0] ++ literalWords clause[1] ++ literalWords clause[2]

def formulaWords (formula : Formula) : List Nat :=
  [formula.variables, formula.clauses.length] ++ formula.clauses.flatMap clauseWords

def formulaBits (formula : Formula) : List Bool := encodeWords (formulaWords formula)

end
end BinPackingGames.Foundations.Complexity
end OAI
end

-- Emit
section
namespace Compact.Emit
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K]
-- Move one bit selected by the source head, and advance the source stack.
def moveOne (i o : K) : Cmd K := .seq (.test i (· == some true) (.push o true) (.push o false)) (.pop i)
def reverseOnto (i o : K) : Cmd K := .loop i Option.isSome (moveOne i o)
private abbrev upd (s : Store K) (k : K) (xs : List Bool) := Function.update s k xs
noncomputable def moveRun {i o : K} (h : i ≠ o) (b : Bool) (xs : List Bool) (s : Store K) (hin : s i = b :: xs) :
 Run (moveOne i o) s (upd (upd s o (b :: s o)) i xs) 3 := by
 have a : Run (.test i (· == some true) (.push o true) (.push o false)) s (upd s o (b :: s o)) 2 := by
   cases b
   · exact Run.no (by simp [hin]) Run.push
   · exact Run.yes (by simp [hin]) Run.push
 have z := Run.seq a (Run.pop (k := i))
 simpa [moveOne,upd,Function.update_of_ne h,hin] using z

noncomputable def reverseRun {i o : K} (h : i ≠ o) (s : Store K) (xs ys : List Bool) :
 Run (reverseOnto i o) (upd (upd s o ys) i xs) (upd (upd s o (xs.reverse ++ ys)) i []) (4*xs.length+1) := by
 induction xs generalizing ys with
 | nil => exact Run.stop (by simp [upd])
 | cons b xs ih =>
   let t := upd (upd s o ys) i (b :: xs)
   have m := moveRun h b xs t (by simp [t,upd])
   have E : upd (upd t o (b :: t o)) i xs = upd (upd s o (b :: ys)) i xs := by
     funext j; by_cases a : j = i <;> by_cases c : j = o <;> simp_all [upd,t,Function.update]
   rw [E] at m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,upd]) m (ih (b::ys))
   simpa [reverseOnto,t,List.reverse_cons,List.append_assoc,Nat.mul_add,Nat.add_assoc] using r

-- Emit a unary word without consuming the counter that supplied its length.
def spread (i o w : K) : Cmd K := .loop i Option.isSome (.seq (.pop i) (.seq (.push o true) (.push w true)))
private def at3 (s : Store K) (i o w : K) (xs ys zs : List Bool) := upd (upd (upd s i xs) o ys) w zs
noncomputable def spreadRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (xs ys zs : List Bool) :
 Run (spread i o w) (at3 s i o w xs ys zs) (at3 s i o w [] (List.replicate xs.length true ++ ys) (List.replicate xs.length true ++ zs)) (4*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [at3,upd,hi,hw])
 | cons b xs ih =>
   let t := at3 s i o w (b::xs) ys zs
   have m := Run.seq (Run.pop (s := t) (k := i)) (Run.seq (Run.push (k := o) (b := true)) (Run.push (k := w) (b := true)))
   have e : ∀ {n} {u : Store K}, Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t u n → u = at3 s i o w xs (true::ys) (true::zs) := by
     intro n u r; cases r with | seq a d => cases a; cases d with | seq b c => cases b; cases c; funext j; by_cases H : j = i <;> by_cases J : j = o <;> by_cases T : j = w <;> simp_all [upd,at3,t,Function.update]
   have m' : Run (.seq (.pop i) (.seq (.push o true) (.push w true))) t (at3 s i o w xs (true::ys) (true::zs)) 3 := e m ▸ m
   have r := Run.more (k := i) (f := Option.isSome) (by simp [t,at3,upd,hi,hw]) m' (ih (true::ys) (true::zs))
   simpa [spread,t,Nat.mul_add,Nat.add_assoc,List.replicate_succ',List.append_assoc] using r

def word (i o w : K) : Cmd K := .seq (.push o false) (.seq (spread i o w) (reverseOnto w i))
noncomputable def wordRun {i o w : K} (hi : i ≠ o) (hw : i ≠ w) (ho : o ≠ w) (s : Store K) (n : Nat) (ys : List Bool) :
 Run (word i o w) (at3 s i o w (List.replicate n true) ys []) (at3 s i o w (List.replicate n true) (encodeWord n ++ ys) []) (8*n+3) := by
   let xs := List.replicate n true
   have swap (j : K) (a b c : List Bool) : at3 s i o w a b c j = (upd (upd (upd s o b) i a) w c) j := by
     by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have hpush : upd (at3 s i o w xs ys []) o (false :: at3 s i o w xs ys [] o) = at3 s i o w xs (false::ys) [] := by
     funext j; by_cases I : j = i <;> by_cases O : j = o <;> by_cases W : j = w <;> simp_all [at3,upd,Function.update]
   have a := Run.push (s := at3 s i o w xs ys []) (k := o) (b := false)
   change Run _ _ (upd _ _ _) _ at a; rw [hpush] at a
   have b := spreadRun hi hw ho s xs (false::ys) []
   let out := encodeWord n ++ ys
   have c := reverseRun hw.symm (upd s o out) xs []
   have ec (a c : List Bool) : upd (upd (upd s o out) i a) w c = at3 s i o w a out c := (funext (fun j => swap j a out c)).symm
   simp only [ec,List.reverse_replicate,List.append_nil,xs,List.length_replicate] at c
   simp only [xs,List.length_replicate,List.append_nil] at b
   have outEq : out = List.replicate n true ++ false :: ys := by simp [out,encodeWord,List.append_assoc]
   rw [outEq] at c
   have d := Run.seq a (Run.seq b c)
   convert d using 1 <;> simp [out,word,xs,encodeWord,List.append_assoc] <;> omega
end Compact.Emit
end

-- Cleanup
section
open Compact.Cmd
namespace Compact.Cleanup
variable {K : Type} [DecidableEq K]
theorem growth {s t : Store K} {p : Cmd K} {n : Nat} (r : Run p s t n) (i : K) : (t i).length ≤ (s i).length+n := by
 induction r with
 | push => simp [Function.update]; split <;> simp_all
 | pop => simp [Function.update]; split <;> simp_all <;> omega
 | seq _ _ a b => omega
 | stop _ => omega
 | yes _ _ h | no _ _ h => omega
 | more _ _ _ h g => omega

def clear (k : K) : Cmd K := .loop k Option.isSome (.pop k)
noncomputable def clearRun (k : K) (s : Store K) (xs : List Bool) : Run (clear k) (Function.update s k xs) (Function.update s k []) (2*xs.length+1) := by
 induction xs with
 | nil => exact Run.stop (by simp)
 | cons b xs ih =>
   have p := Run.pop (k := k) (s := Function.update s k (b::xs))
   simp only [Function.update_self,List.tail_cons,Function.update_idem] at p
   have r := Run.more (k := k) (f := Option.isSome) (by simp) p ih
   convert r using 1 <;> first | omega | rfl | (simp; omega)

def wipe (idle : K) : List K → Cmd K
 | [] => clear idle
 | i :: is => .seq (clear i) (wipe idle is)
noncomputable def wipeRun (idle : K) (ks : List K) (s : Store K) (B : Nat) (bound : ∀ i, (s i).length ≤ B) :
 Σ n, Run (wipe idle ks) s (fun i => if i ∈ idle::ks then [] else s i) n ×' (n ≤ (ks.length+1)*(2*B+1)) := by
 induction ks generalizing s with
 | nil =>
   have r := clearRun idle s (s idle)
   rw [Function.update_eq_self] at r
   exact ⟨2*(s idle).length+1,by change Run (clear idle) _ _ _; convert r using 1; funext j; by_cases h : j = idle <;> simp [Function.update,h],by simpa using Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound idle)) 1⟩
 | cons k ks ih =>
   have r := clearRun k s (s k); rw [Function.update_eq_self] at r
   obtain ⟨n,t,h⟩ := ih (Function.update s k []) (fun i => by by_cases H : i = k <;> simp_all [Function.update])
   refine ⟨n+(2*(s k).length+1),?_,?_⟩
   · change Run (.seq _ _) _ _ _; convert Run.seq r t using 1
     funext j; by_cases A : j = idle <;> by_cases B : j = k <;> by_cases C : j ∈ ks <;> simp_all [Function.update]
   · change _ ≤ ((ks.length+1)+1)*(2*B+1); rw [Nat.succ_mul (ks.length+1) (2*B+1)]; exact Nat.add_le_add h (by have := bound k; omega)
noncomputable def others [Fintype K] (a : K) : List K := (Finset.univ.erase a).toList
@[simp] theorem mem_others [Fintype K] {i a : K} : i ∈ others a ↔ i ≠ a := by simp [others]
noncomputable def finish [Fintype K] (p : Cmd K) (a o : K) : Cmd K := .seq p (.seq (wipe o (others a)) (Emit.reverseOnto a o))
noncomputable def finishRun [Fintype K] {p : Cmd K} {i a o : K} (ha : a ≠ o) {x y : List Bool} {s : Store K} {n : Nat}
 (r : Run p (singleStack i x) s n) (out : s a = y.reverse) :
 Σ m, Run (finish p a o) (singleStack i x) (singleStack o y) m ×' (m ≤ n+((others a).length+1)*(2*(x.length+n)+1)+(4*(x.length+n)+1)) := by
 have bound j : (s j).length ≤ x.length+n := (growth r j).trans (by by_cases h : j = i <;> simp [singleStack,h])
 obtain ⟨b,w,hb⟩ := wipeRun o (others a) s _ bound
 let nils : Store K := fun _ => []
 have rev := Emit.reverseRun ha nils y.reverse []
 have start : (fun j => if j ∈ o :: others a then [] else s j) = Function.update (Function.update nils o []) a y.reverse := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [Function.update,nils]
 have done : Function.update (Function.update nils o y) a [] = singleStack o y := by
   funext j; by_cases H : j = a <;> by_cases G : j = o <;> simp_all [singleStack,Function.update,nils]
 rw [start] at w
 simp only [List.reverse_reverse,List.append_nil,done,List.length_reverse] at rev
 have hlen := bound a; rw [out,List.length_reverse] at hlen
 exact ⟨_,Run.seq r (Run.seq w rev),by omega⟩
end Compact.Cleanup
end

-- Prim
section
namespace Compact.Prim
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {J : Type} [DecidableEq J]
private abbrev U (s : Store J) (k : J) (v : List Bool) := Function.update s k v
def clear (d : J) : Cmd J := .loop d Option.isSome (.pop d)
noncomputable def clearRun (d : J) (s : Store J) : Run (clear d) s (U s d []) (2*(s d).length+1) := by
 suffices H : ∀ xs : List Bool, Run (clear d) (U s d xs) (U s d []) (2*xs.length+1) by simpa using H (s d)
 intro xs; induction xs with
 | nil => exact Run.stop (by simp [U])
 | cons b xs ih =>
   have p := Run.pop (s := U s d (b::xs)) (k := d)
   simp [U] at p
   have r := Run.more (k:=d) (f:=Option.isSome) (by simp) p ih
   convert r using 1 <;> rfl

def splitBit (f : Bool → Bool) (w i d : J) : Cmd J := .test w (· == some true)
 (.seq (.push i true) (.seq (.push d (f true)) (.pop w)))
 (.seq (.push i false) (.seq (.push d (f false)) (.pop w)))
def splitBack (f : Bool → Bool) (w i d : J) : Cmd J := .loop w Option.isSome (splitBit f w i d)
private abbrev A (s : Store J) (w i d : J) (xs ys zs : List Bool) := U (U (U s d zs) i ys) w xs
private noncomputable def splitRun (f : Bool → Bool) {w i d : J} (wi : w ≠ i) (wd : w ≠ d) (id' : i ≠ d) (s : Store J) (xs ys zs : List Bool) :
 Run (splitBack f w i d) (A s w i d xs ys zs) (A s w i d [] (xs.reverse ++ ys) (xs.reverse.map f ++ zs)) (5*xs.length+1) := by
 induction xs generalizing ys zs with
 | nil => exact Run.stop (by simp [A,U])
 | cons b xs ih =>
   let t := A s w i d (b::xs) ys zs
   have p := Run.seq (Run.push (s:=t) (k:=i) (b:=b)) (Run.seq (Run.push (k:=d) (b:=f b)) (Run.pop (k:=w)))
   have E : Function.update (Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w (((Function.update (Function.update t i (b::t i)) d (f b :: (Function.update t i (b::t i)) d)) w).tail) = A s w i d xs (b::ys) (f b::zs) := by
     dsimp [t,A,U]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   rw [E] at p
   have q : Run (splitBit f w i d) t (A s w i d xs (b::ys) (f b::zs)) 4 := by
     cases b
     · exact Run.no (by simp [t,A,U]) p
     · exact Run.yes (by simp [t,A,U]) p
   have r := Run.more (k:=w) (f:=Option.isSome) (by simp [t,A,U]) q (ih (b::ys) (f b::zs))
   convert r using 1 <;> first | rfl | simp [List.reverse_cons,List.append_assoc]

def clone (f : Bool → Bool) (d i w : J) : Cmd J := .seq (clear d) (.seq (Emit.reverseOnto i w) (splitBack f w i d))
noncomputable def cloneRun (f : Bool → Bool) {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (clone f d i w) s (U s d ((s i).map f)) (2*(s d).length+9*(s i).length+3) := by
 have a := clearRun d s
 have b := Emit.reverseRun iw (U s d []) (s i) []
 have c := splitRun f iw.symm dw.symm di.symm s (s i).reverse [] []
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b c
 convert Run.seq a (Run.seq (p:=Emit.reverseOnto i w) (q:=splitBack f w i d) (s:=U s d []) (t:=A s w i d (s i).reverse [] []) (by convert b using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))) c) using 1
 · rfl
 · (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

def len (d i w : J) := clone (fun _ => true) d i w
abbrev copyLen (d src w : J) := len d src w
noncomputable def lenRun {d i w : J} (di : d ≠ i) (dw : d ≠ w) (iw : i ≠ w) (s : Store J) (empty : s w = []) :
 Run (len d i w) s (U s d (List.replicate (s i).length true)) (2*(s d).length+9*(s i).length+3) := by
 simpa [len,List.map_const'] using cloneRun (fun _ => true) di dw iw s empty

def emit (r out w : J) : Cmd J := .seq (Emit.reverseOnto r w) (.seq (splitBack (fun _ => true) w r out) (.push out false))
noncomputable def emitRun {r out w : J} (ro : r ≠ out) (rw' : r ≠ w) (ow : out ≠ w) (s : Store J) (empty : s w = []) :
 Run (emit r out w) s (U s out ((encodeWord (s r).length).reverse ++ s out)) (9*(s r).length+3) := by
 have a := Emit.reverseRun rw' s (s r) []
 have b := splitRun (fun _ => true) rw'.symm ow.symm ro s (s r).reverse [] (s out)
 simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.map_const'] at a b
 let t := A s w r out [] (s r) (List.replicate (s r).length true ++ s out)
 have p := Run.push (s:=t) (k:=out) (b:=false)
 have a' : Run (Emit.reverseOnto r w) s (A s w r out (s r).reverse [] (s out)) (4*(s r).length+1) := by convert a using 1 <;> (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 convert Run.seq a' (Run.seq b p) using 1
 · rfl
 · simp only [encodeWord,List.reverse_append,List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]; dsimp [t,A]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 · omega

private def skipN (n x : J) : Cmd J := .loop n Option.isSome (.seq (.pop n) (.pop x))
private noncomputable def skipRun {n x : J} (nx : n ≠ x) (s : Store J) (ns xs : List Bool) :
 Run (skipN n x) (U (U s x xs) n ns) (U (U s x (xs.drop ns.length)) n []) (3*ns.length+1) := by
 induction ns generalizing xs with
 | nil => simpa [skipN] using (Run.stop (p:=Cmd.seq (.pop n) (.pop x)) (k:=n) (f:=Option.isSome) (s:=U (U s x xs) n []) (by simp [U]))
 | cons b ns ih =>
   let t := U (U s x xs) n (b::ns)
   have a := Run.seq (Run.pop (s:=t) (k:=n)) (Run.pop (k:=x))
   have a' : Run (.seq (.pop n) (.pop x)) t (U (U s x xs.tail) n ns) 2 := by convert a using 1; dsimp [t]; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   have r := Run.more (k:=n) (f:=Option.isSome) (by simp [t,U]) a' (ih xs.tail)
   convert r using 1
   · rfl
   · cases xs <;> simp [List.drop_succ_cons]
   · simp; omega

def read (d idx input : J) (w : Fin 3 → J) : Cmd J :=
 .seq (len (w 0) idx (w 2)) (.seq (clone id (w 1) input (w 2)) (.seq (skipN (w 0) (w 1)) (.seq (clear d) (.seq (.test (w 1) (· == some true) (.push d true) (.pop d)) (clear (w 1))))))

private noncomputable def bitRun (x d : J) (s : Store J) (e : s d = []) :
 Run (.test x (· == some true) (.push d true) (.pop d)) s (U s d (List.replicate (if (s x).head?.getD false then 1 else 0) true)) 2 := by
 cases h : (s x).head? with
 | none => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
 | some b => cases b with
   | false => exact Run.no (by simp [h]) (by simpa [h,e,U] using (Run.pop (k:=d) (s:=s)))
   | true => exact Run.yes (by simp [h]) (by simpa [h,e,U] using (Run.push (k:=d) (b:=true) (s:=s)))

noncomputable def readRun {d idx input : J} {w : Fin 3 → J} (inj : Function.Injective w)
 (hd : ∀ j, w j ≠ d) (hi : ∀ j, w j ≠ idx) (hx : ∀ j, w j ≠ input) (s : Store J) (empty : ∀ j, s (w j) = []) :
 Run (read d idx input w) s (U s d (List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true))
 (12*(s idx).length+9*(s input).length+2*(s d).length+2*((s input).length-(s idx).length)+11) := by
 have hn : w 0 ≠ w 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (inj h)
 have hn2 : w 0 ≠ w 2 := fun h => (by decide : (0:Fin 3) ≠ 2) (inj h)
 have hx2 : w 1 ≠ w 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (inj h)
 let ns := List.replicate (s idx).length true
 let xs := s input
 let ys := xs.drop ns.length
 let result := List.replicate (if ys.head?.getD false then 1 else 0) true
 let t := U s (w 0) ns
 let u := U s (w 1) ys
 let v := U u d []
 have a := lenRun (hi 0) hn2 (hi 2).symm s (empty 2)
 have b := cloneRun id (hx 1) hx2 (hx 2).symm t (by simp [t,U,hn2.symm,empty])
 simp only [List.map_id] at b
 have c := skipRun hn s ns xs
 have c' : Run (skipN (w 0) (w 1)) (U t (w 1) (t input)) u (3*ns.length+1) := by
   convert c using 1
   · dsimp [xs,t]; have := hx 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
   · dsimp [ys,u]; have := empty 0; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 have f := clearRun d u
 have g := bitRun (w 1) d v (by simp [v,U])
 have gv : v (w 1) = ys := by simp [v,u,U,hd 1]
 rw [gv] at g
 have z := clearRun (w 1) (U v d result)
 have allr := Run.seq a (Run.seq b (Run.seq c' (Run.seq f (Run.seq g z))))
 have res : result = List.replicate (if (s input)[(s idx).length]?.getD false then 1 else 0) true := by simp [result,ys,xs,ns]
 have finalE : U (U v d result) (w 1) [] = U s d result := by dsimp only [v,u]; have := hd 1; have := empty 1; (funext j; simp only [U, Function.update]; split_ifs <;> (subst_vars <;> simp_all))
 change Run _ _ (U (U v d result) (w 1) []) _ at allr
 rw [finalE,res] at allr
 convert allr using 1
 · rfl
 · simp [t,u,v,U,hn.symm,(hd 1).symm,hd 1,(hx 0).symm,empty,ys,xs,ns]; omega

noncomputable def copyLenRun {d src w : J} (ds : d ≠ src) (dw : d ≠ w) (sw : src ≠ w) (s : Store J) (empty : s w = []) :
 Run (copyLen d src w) s (U s d (List.replicate (s src).length true)) (2*(s d).length+9*(s src).length+3) := lenRun ds dw sw s empty

theorem readCost_le (d i x : Nat) : 12*i+9*x+2*d+2*(x-i)+11 ≤ 12*(1+d+i+x) := by omega

end Compact.Prim
end

-- Physical
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
abbrev J (K : Type) (N : Nat) := K ⊕ Fin N ⊕ (Fin 3 ⊕ Fin 3)
abbrev reg (k : K) : J K N := .inl k
abbrev slot (i : Fin N) : J K N := .inr (.inl i)
abbrev io (i : Fin 3) : J K N := .inr (.inr (.inl i))
abbrev tmp (i : Fin 3) : J K N := .inr (.inr (.inr i))
def repr (x : List Bool) (f : Bank N) (s : S K) : Store (J K N)
 | .inl k => List.replicate (s.reg k) true
 | .inr (.inl i) => List.replicate (f i) true
 | .inr (.inr (.inl i)) => if i = 0 then x else if i = 1 then (encodeWords s.words).reverse else []
 | .inr (.inr (.inr _)) => []
@[simp] theorem setSlot (x f s) (i : Fin N) (n : Nat) : Function.update (repr (K:=K) x f s) (slot i) (List.replicate n true) = repr x (Function.update f i n) s := by
 funext j; rcases j with k|(l|(u|v)); swap; by_cases h : l=i <;> simp [Function.update,repr,h]; all_goals rfl
@[simp] theorem setReg (x) (f : Bank N) (s : S K) (k : K) (n c : Nat) : Function.update (repr x f s) (reg k) (List.replicate n true) = repr x f (s.put k n c) := by
 funext j; rcases j with k'|(l|z)
 · by_cases h : k'=k <;> simp [repr,S.put,Function.update,h]
 · rfl
 · cases z <;> rfl
theorem wordsAppend (ws : List Nat) (n : Nat) : encodeWords (ws++[n]) = encodeWords ws ++ encodeWord n := by
 induction ws <;> simp_all [encodeWords,List.append_assoc]
@[simp] theorem setOut (x f) (s : S K) (n c : Nat) : Function.update (repr (N:=N) x f s) (io 1) ((encodeWord n).reverse ++ (encodeWords s.words).reverse) = repr x f ⟨s.reg,s.words++[n],c⟩ := by
 funext j; rcases j with k|(l|(u|v))
 · rfl
 · rfl
 · fin_cases u <;> simp [Function.update,repr,wordsAppend,List.reverse_append]
 · rfl
noncomputable def layout (K : Type) [DecidableEq K] (N : Nat) : Layout K (J K N) N where
 C := 20
 scale := by decide
 reg := reg
 slot := slot
 repr := repr
 headR := by intros; rfl
 headL := by intros; rfl
 updateL := setSlot
 tick := by intros; rfl
 snapshot i k := Prim.len (slot i) (reg k) (tmp 0)
 snapRun x f s i k hi := by
   have r := Prim.lenRun (d:=slot i) (i:=reg k) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [show (repr x f s (reg k)).length = s.reg k by simp [repr],show (repr x f s (slot i)).length = 0 by simp [repr,hi],setSlot] at r
   exact ⟨_,r,by omega⟩
end Compact.Reg.Phys
end

-- Base
section
namespace Compact.Reg.Phys
open Cmd OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] {N : Nat}
private theorem rlen (x) (f : Bank N) (s : S K) (k : K) : (repr x f s (reg k)).length = s.reg k := List.length_replicate
private theorem ri (x) (f : Bank N) (s : S K) : repr x f s (io 0) = x := rfl
private theorem ro (x) (f : Bank N) (s : S K) : repr x f s (io 1) = (encodeWords s.words).reverse := rfl
noncomputable def base (K : Type) [DecidableEq K] (N : Nat) : Base (layout K N) where
 zero d k := ⟨Prim.clear (reg k),fun x f s _ => by
   have r := Prim.clearRun (reg k) (repr x f s)
   have e := setReg x f s k (0) (1+s.reg k)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   simp only [List.replicate_zero] at e
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 inc d k := ⟨.push (reg k) true,fun x f s _ => by
   have r := Run.push (s:=repr x f s) (k:=reg k) (b:=true)
   have e := setReg x f s k (s.reg k+1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [List.replicate_succ] at e
   change Run _ _ (Function.update _ _ (true :: List.replicate (s.reg k) true)) _ at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 dec d k := ⟨.pop (reg k),fun x f s _ => by
   have r := Run.pop (s:=repr x f s) (k:=reg k)
   have e := setReg x f s k (s.reg k-1) (1)
   change Run _ _ (Function.update _ _ _) _ at r
   have drop : (repr x f s (reg k)).tail = List.replicate (s.reg k-1) true := by simp [repr,List.tail_replicate]
   rw [drop] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 len d k := ⟨Prim.len (reg k) (io 0) (tmp 0),fun x f s _ => by
   have r := Prim.lenRun (d:=reg k) (i:=io 0) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   have e := setReg x f s k (x.length) (1+s.reg k+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 read d k j := ⟨Prim.read (reg k) (reg j) (io 0) tmp,fun x f s _ => by
   have r := Prim.readRun (d:=reg k) (idx:=reg j) (input:=io 0) (w:=tmp) (by intro a b h; simpa using h) (by simp) (by simp) (by simp) (repr x f s) (fun _ => rfl)
   have e := setReg x f s k (if x[s.reg j]?.getD false then 1 else 0) (1+s.reg k+s.reg j+x.length)
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ri] at r
   rw [e] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
 emit d k := ⟨Prim.emit (reg k) (io 1) (tmp 0), fun x f s _ => by
   have r := Prim.emitRun (r:=reg k) (out:=io 1) (w:=tmp 0) (by simp) (by simp) (by simp) (repr x f s) rfl
   change Run _ _ (Function.update _ _ _) _ at r
   simp only [rlen,ro] at r
   rw [setOut x f s (s.reg k) (s.work+(1+s.reg k))] at r
   exact ⟨_,r,by change s.work*20+_ ≤ (s.work+_)*20; omega⟩⟩
end Compact.Reg.Phys
end

-- Realize
section
namespace Compact.Reg
open Cmd Phys Polynomial Turing OAI.BinPackingGames.Foundations.Complexity
variable {K : Type} [DecidableEq K] [Fintype K]
noncomputable def realize (p : P K) (F : List Bool → A) (enc : A → List Bool) (T : Polynomial Nat)
 (words : ∀ x, encodeWords (p.exec x S.init).words = enc (F x))
 (cost : ∀ x, (p.exec x S.init).work ≤ T.eval x.length) : TM2ComputableInPolyTime id enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o id enc F u
 intro x
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F x)).reverse := by change (encodeWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   simp [z]; have := cost x; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X,id_eq]
 gcongr
end Compact.Reg
end

-- FiniteRegs
section
/- A fixed register term mentions only finitely many locations. -/
namespace Compact.Reg
namespace P
def top : P Nat → Nat
 | .zero r | .inc r | .dec r | .len r | .emit r => r
 | .read d i => max d i | .seq a b => max a.top b.top
 | .branch r a b => max r (max a.top b.top) | .repeatN r b => max r b.top

def trim (n : Nat) (p : P Nat) (h : p.top < n) : P (Fin n) := match p with
 | .zero r => .zero ⟨r,h⟩ | .inc r => .inc ⟨r,h⟩ | .dec r => .dec ⟨r,h⟩ | .len r => .len ⟨r,h⟩ | .emit r => .emit ⟨r,h⟩
 | .read d i => .read ⟨d,lt_of_le_of_lt (le_max_left ..) h⟩ ⟨i,lt_of_le_of_lt (le_max_right ..) h⟩
 | .seq a b => .seq (trim n a (lt_of_le_of_lt (le_max_left ..) h)) (trim n b (lt_of_le_of_lt (le_max_right ..) h))
 | .branch r a b => .branch ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n a (lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) h)) (trim n b (lt_of_le_of_lt ((le_max_right ..).trans (le_max_right ..)) h))
 | .repeatN r b => .repeatN ⟨r,lt_of_le_of_lt (le_max_left ..) h⟩ (trim n b (lt_of_le_of_lt (le_max_right ..) h))

def restrict (n : Nat) (s : S Nat) : S (Fin n) := ⟨fun j => s.reg j.val,s.words,s.work⟩
private theorem restrict_put {n} (s : S Nat) (r : Fin n) (v c) : (restrict n s).put r v c = restrict n (s.put r.val v c) := by
 unfold S.put restrict; congr 1; funext j; by_cases e : j = r
 · subst j; simp
 · simp [Function.update_of_ne e,Function.update_of_ne (show j.val ≠ r.val from fun h => e (Fin.ext h))]
private theorem restrict_tick (n s c) : (restrict n s).tick c = restrict n (s.tick c) := rfl

theorem trim_exec (p : P Nat) (x n h) (s : S Nat) : (trim n p h).exec x (restrict n s) = restrict n (p.exec x s) := by
 induction p generalizing s with
 | zero | inc | dec | len | read => apply restrict_put
 | emit => rfl
 | seq a b ia ib => simp only [trim,P.exec,ia,ib]
 | branch r a b ia ib => simp only [trim,P.exec,restrict_tick]; change (if s.reg r ≠ 0 then _ else _) = _; split <;> rename_i hh <;> simp_all
 | repeatN r b ib =>
   have aux (k : Nat) (t : S Nat) (hb : b.top < n) : (fun z => ((trim n b hb).exec x z).tick 1)^[k] (restrict n t) = restrict n ((fun z => (b.exec x z).tick 1)^[k] t) := by
     induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,ib,restrict_tick]
   simp only [trim,P.exec,restrict_tick]; apply aux
abbrev finite (p : P Nat) : P (Fin (p.top+1)) := trim _ p (Nat.lt_succ_self _)
theorem finite_exec (p : P Nat) (x) : p.finite.exec x S.init = restrict _ (p.exec x S.init) := trim_exec p x (p.top+1) (Nat.lt_succ_self _) S.init
end P
end Compact.Reg
end

-- WS
section
/- Word streams compiled to the Compact.Reg register machine.
Register macros adapted from the t_7d9f7135 release (OpenAI/openai math,
3344da59991ed94f9ba711217b29c1d760badfa6; see LICENSE.openai). -/
namespace Compact.WS
open Compact.Reg

theorem iterInc (x : List Bool) (r : Nat) (s : S Nat) (n : Nat) : (fun t => ((P.inc r).exec x t).tick 1)^[n] s = ⟨Function.update s.reg r (s.reg r+n),s.words,s.work+2*n⟩ := by
 induction n with
 | zero => simp [Function.update_eq_self]
 | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.mul_succ,Nat.add_assoc]

def acc (d r : Nat) : P Nat := .repeatN r (.inc d)
theorem acc_exec (d r : Nat) (x) (s : S Nat) : (acc d r).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 unfold acc; rw [P.exec,iterInc]; simp only [S.tick]; congr 1; omega

def copy (d r : Nat) : P Nat := .seq (.zero d) (acc d r)
theorem copy_exec (x) (s : S Nat) {d r} (h : r ≠ d) : (copy d r).exec x s = ⟨Function.update s.reg d (s.reg r),s.words,s.work+2+s.reg d+3*s.reg r⟩ := by
 simp [copy,P.exec,S.put,acc_exec,Function.update_of_ne h,Function.update_idem]; omega

def minus (d r : Nat) : P Nat := .repeatN r (.dec d)
theorem minus_exec (x) (s : S Nat) (d r : Nat) : (minus d r).exec x s = ⟨Function.update s.reg d (s.reg d - s.reg r),s.words,s.work+1+3*s.reg r⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((P.dec d).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d-n),t.words,t.work+2*n⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [P.exec,S.tick,S.put,Function.update_idem,Nat.sub_sub,Nat.mul_succ,Nat.add_assoc]
 unfold minus; rw [P.exec,aux]; simp only [S.tick]; congr 1; omega

def madd (d a b : Nat) : P Nat := .repeatN a (acc d b)
theorem madd_exec (x) (s : S Nat) (d a b : Nat) (hb : b ≠ d) : (madd d a b).exec x s = ⟨Function.update s.reg d (s.reg d+s.reg a*s.reg b),s.words,s.work+1+s.reg a+s.reg a*(2+3*s.reg b)⟩ := by
 have aux (t : S Nat) (n : Nat) : (fun u => ((acc d b).exec x u).tick 1)^[n] t = ⟨Function.update t.reg d (t.reg d+n*t.reg b),t.words,t.work+n*(2+3*t.reg b)⟩ := by
   induction n with
   | zero => simp [Function.update_eq_self]
   | succ n ih => rw [Function.iterate_succ_apply',ih,acc_exec]; simp [Function.update_of_ne hb,S.tick,Function.update_idem,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega
 unfold madd; rw [P.exec,aux]; simp [S.tick,Nat.add_assoc]

def bump (d : Nat) : Nat → P Nat
 | 0 => .zero d | n+1 => .seq (bump d n) (.inc d)
theorem bump_exec (x) (s : S Nat) (d n) : (bump d n).exec x s = ⟨Function.update s.reg d n,s.words,s.work+1+s.reg d+n⟩ := by
 induction n with
 | zero => simp [bump,P.exec,S.put,Nat.add_assoc]
 | succ n ih => simp [bump,P.exec,S.put,ih,Function.update_idem,Nat.add_assoc]

/-- A bounded loop, stated as an invariant over the actual iterates. -/
theorem loop (x : List Bool) (r : Nat) (b : P Nat) (s : S Nat) (I : Nat → S Nat → Prop)
 (h0 : I 0 (s.tick (1+s.reg r))) (hs : ∀ k z, k < s.reg r → I k z → I (k+1) ((b.exec x z).tick 1)) :
 I (s.reg r) ((P.repeatN r b).exec x s) := by
 have h : ∀ k ≤ s.reg r, I k ((fun t => (b.exec x t).tick 1)^[k] (s.tick (1+s.reg r))) := by
   intro k hk
   induction k with
   | zero => exact h0
   | succ k ih => rw [Function.iterate_succ_apply']; exact hs k _ (by omega) (ih (by omega))
 exact h _ le_rfl

inductive Op | add | sub | mul
def Op.eval : Op → Nat → Nat → Nat | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul
def Op.combine (op : Op) (d : Nat) : P Nat := match op with
 | .add => .seq (copy d (d+1)) (acc d (d+2))
 | .sub => .seq (copy d (d+1)) (minus d (d+2))
 | .mul => .seq (.zero d) (madd d (d+1) (d+2))
theorem combine_spec (op : Op) (d x) (s : S Nat) : let t := (op.combine d).exec x s
 t.reg = Function.update s.reg d (op.eval (s.reg (d+1)) (s.reg (d+2))) ∧ t.words = s.words := by
 cases op <;> simp [Op.combine,Op.eval,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,Function.update_of_ne (show d+2 ≠ d by omega),Function.update_idem,S.put]

/-- Bounded arithmetic over the input bits; `sum n b` binds a new loop index. -/
inductive E : Type → Type 1 where
 | var (a : α) : E α
 | const (n : Nat) : E α
 | len : E α
 | read (i : E α) : E α
 | bin (op : Op) (a b : E α) : E α
 | cond (c y n : E α) : E α
 | sum (n : E α) (b : E (Option α)) : E α

namespace E
def val (x : List Bool) : (α → Nat) → E α → Nat
 | v, .var a => v a
 | _, .const n => n
 | _, .len => x.length
 | v, .read i => if x[val x v i]?.getD false then 1 else 0
 | v, .bin op a b => op.eval (val x v a) (val x v b)
 | v, .cond c a b => if val x v c ≠ 0 then val x v a else val x v b
 | v, .sum n b => ∑ j ∈ Finset.range (val x v n), val x (fun o => o.elim j v) b

def code : (α → Nat) → Nat → E α → P Nat
 | ref, d, .var a => copy d (ref a)
 | _, d, .const n => bump d n
 | _, d, .len => .len d
 | ref, d, .read i => .seq (code ref d i) (.read d d)
 | ref, d, .bin op a b => .seq (code ref (d+1) a) (.seq (code ref (d+2) b) (op.combine d))
 | ref, d, .cond c y n => .seq (code ref d c) (.branch d (code ref d y) (code ref d n))
 | ref, d, .sum n b => .seq (code ref (d+1) n) (.seq (.zero d) (.seq (.zero (d+2))
     (.repeatN (d+1) (.seq (code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))))))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (e : E α) (s t : S Nat) :=
 t.reg d = e.val x (s.reg ∘ ref) ∧ (∀ j < d, t.reg j = s.reg j) ∧ t.words = s.words

theorem envEq {ref : α → Nat} {s t : S Nat} {d : Nat} (hr : ∀ a, ref a < d) (hf : ∀ j < d, t.reg j = s.reg j) : t.reg ∘ ref = s.reg ∘ ref := funext fun a => hf _ (hr a)

theorem code_spec (e : E α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d e s ((code ref d e).exec x s) := by
 induction e generalizing d s with
 | var a => simp [At,code,copy_exec x s (Nat.ne_of_lt (hr a)),val,Function.comp_def]; intro j h; exact Function.update_of_ne (by omega) ..
 | const n => simp [At,code,bump_exec,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | len => simp [At,code,P.exec,S.put,val]; intro j h; exact Function.update_of_ne (by omega) ..
 | read i ih =>
   obtain ⟨he,hf,hw⟩ := ih ref d hr s; simp [At,code,P.exec,S.put,val,he,hw]; intro j h; rw [Function.update_of_ne (by omega : j ≠ d),hf _ h]
 | bin op a b ia ib =>
   let t := (code ref (d+1) a).exec x s
   let u := (code ref (d+2) b).exec x t
   have ha := ia ref (d+1) (fun j => by have := hr j; omega) s
   have hb := ib ref (d+2) (fun j => by have := hr j; omega) t
   obtain ⟨h,w⟩ := combine_spec op d x u
   change At x ref d _ s ((op.combine d).exec x u)
   refine ⟨?_,?_,?_⟩
   · rw [h,Function.update_self,hb.2.1 (d+1) (by omega),ha.1,hb.1,envEq (d:=d+1) (fun j => by have := hr j; omega) ha.2.1]; rfl
   · intro j hj; rw [h,Function.update_of_ne (by omega : j ≠ d),hb.2.1 _ (by omega),ha.2.1 _ (by omega)]
   · rw [w,hb.2.2,ha.2.2]
 | cond c y n ic iy ineg =>
   let t := (code ref d c).exec x s
   obtain ⟨he,hf,hw⟩ : At x ref d c s t := ic ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   split <;> rename_i h
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hy.1 (And.intro (fun j hj => (hy.2.1 j hj).trans (hf j hj)) (hy.2.2.trans hw)))
   · simpa [At,val,← he,h,S.tick,envEq hr hf] using (show _ from And.intro hn.1 (And.intro (fun j hj => (hn.2.1 j hj).trans (hf j hj)) (hn.2.2.trans hw)))
 | sum n b ihn ihb =>
   let t := (code ref (d+1) n).exec x s
   have hn : At x ref (d+1) n s t := ihn ref (d+1) (fun j => by have := hr j; omega) s
   let u := ((P.zero (d+2)).exec x ((P.zero d).exec x t))
   let ρ := fun o : Option _ => o.elim (d+2) ref
   have hρ (o) : ρ o < d+3 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.val x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.reg d = ∑ j ∈ Finset.range k, f j ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ z.words = s.words
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by
     simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hn.2.1 j (by omega)]
   have cnt : u.reg (d+1) = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x (d+1) (.seq (code ρ (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u I (by
       refine ⟨by simp [u,P.exec,S.put,S.tick],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj,by simp [u,P.exec,S.put,S.tick,hn.2.2]⟩)
     (by
       intro k z _ ⟨hz0,hz2,hzf,hzw⟩
       let v := (code ρ (d+3) b).exec x z
       have hb := ihb ρ (d+3) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz2
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,acc_exec,S.put,S.tick]
       refine ⟨?_,?_,?_,?_⟩
       · simp [Function.update_of_ne (by omega : d ≠ d+2),hb.2.1 d (by omega),hz0,hb.1,Finset.sum_range_succ,f,v]
       · simp [hb.2.1 (d+2) (by omega),hz2,Function.update_of_ne (by omega : d+2 ≠ d)]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+2),Function.update_of_ne (by omega : j ≠ d),hb.2.1 j (by omega),hzf j hj]
       · simp [hb.2.2,hzw])
   rw [cnt] at main
   exact ⟨main.1,main.2.2.1,main.2.2.2⟩
end E

/-- Streams of words: ranges bind a new index, guards test nonzero values. -/
inductive W : Type → Type 1 where
 | nil : W α
 | word (e : E α) : W α
 | cat (a b : W α) : W α
 | range (n : E α) (b : W (Option α)) : W α
 | guard (c : E α) (y n : W α) : W α

namespace W
def eval (x : List Bool) : (α → Nat) → W α → List Nat
 | _, .nil => []
 | v, .word e => [e.val x v]
 | v, .cat a b => eval x v a ++ eval x v b
 | v, .range n b => (List.range (n.val x v)).flatMap fun j => eval x (fun o => o.elim j v) b
 | v, .guard c y n => if c.val x v ≠ 0 then eval x v y else eval x v n

def code : (α → Nat) → Nat → W α → P Nat
 | _, d, .nil => .zero d
 | ref, d, .word e => .seq (e.code ref d) (.emit d)
 | ref, d, .cat a b => .seq (code ref d a) (code ref d b)
 | ref, d, .range n b => .seq (n.code ref d) (.seq (.zero (d+1)) (.repeatN d (.seq (code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))))
 | ref, d, .guard c y n => .seq (c.code ref d) (.branch d (code ref d y) (code ref d n))

def At (x : List Bool) (ref : α → Nat) (d : Nat) (w : W α) (s t : S Nat) :=
 t.words = s.words ++ w.eval x (s.reg ∘ ref) ∧ ∀ j < d, t.reg j = s.reg j

theorem code_spec (w : W α) (x : List Bool) (ref : α → Nat) (d) (hr : ∀ a, ref a < d) (s : S Nat) : At x ref d w s ((code ref d w).exec x s) := by
 induction w generalizing d s with
 | nil => simp [At,code,eval,P.exec,S.put]; intro j h; exact Function.update_of_ne (by omega) ..
 | word e =>
   have h := E.code_spec e x ref d hr s
   simp [At,code,eval,P.exec,h.2.2,h.1]; exact h.2.1
 | cat a b ia ib =>
   have ha := ia ref d hr s; have hb := ib ref d hr ((code ref d a).exec x s)
   unfold At at ha hb
   rw [E.envEq hr ha.2] at hb
   exact ⟨by simp [code,P.exec,eval,hb.1,ha.1],fun j hj => (hb.2 j hj).trans (ha.2 j hj)⟩
 | guard c y n iy ineg =>
   let t := (c.code ref d).exec x s
   obtain ⟨he,hf,hw⟩ := E.code_spec c x ref d hr s
   have hy := iy ref d hr (t.tick 1); have hn := ineg ref d hr (t.tick 1)
   change At x ref d _ s (if t.reg d ≠ 0 then _ else _)
   have ev : (t.tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr hf
   unfold At at hy hn
   rw [ev] at hy hn
   split <;> rename_i h <;> rw [he] at h
   · exact ⟨by rw [hy.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hy.2 j hj).trans (hf j hj)⟩
   · exact ⟨by rw [hn.1]; simp [eval,h,S.tick]; exact hw,fun j hj => (hn.2 j hj).trans (hf j hj)⟩
 | range n b ib =>
   let t := (n.code ref d).exec x s
   have hn : E.At x ref d n s t := E.code_spec n x ref d hr s
   let u := (P.zero (d+1)).exec x t
   let ρ := fun o : Option _ => o.elim (d+1) ref
   have hρ (o) : ρ o < d+2 := by cases o <;> simp [ρ] <;> first | omega | (have := hr ‹_›; omega)
   let f := fun j => b.eval x (fun o => o.elim j (s.reg ∘ ref))
   let I := fun k (z : S Nat) => z.words = s.words ++ (List.range k).flatMap f ∧ z.reg (d+1) = k ∧ ∀ j < d, z.reg j = s.reg j
   have hu (j) (hj : j < d) : u.reg j = s.reg j := by simp [u,P.exec,S.put,Function.update_of_ne (by omega : j ≠ d+1),hn.2.1 j hj]
   have cnt : u.reg d = n.val x (s.reg ∘ ref) := by simp [u,P.exec,S.put,hn.1]
   have main := loop x d (.seq (code ρ (d+2) b) (.inc (d+1))) u I
     ⟨by simp [u,P.exec,S.put,S.tick,hn.2.2],by simp [u,P.exec,S.put,S.tick],fun j hj => by simpa [S.tick] using hu j hj⟩
     (by
       intro k z _ ⟨hzw,hz1,hzf⟩
       have hb := ib ρ (d+2) hρ z
       unfold At at hb
       have env : z.reg ∘ ρ = fun o => o.elim k (s.reg ∘ ref) := by
         funext o; cases o with
         | none => exact hz1
         | some a => exact hzf _ (hr a)
       rw [env] at hb
       simp only [P.exec,S.put,S.tick]
       refine ⟨?_,?_,?_⟩
       · simp [hb.1,hzw,List.range_succ,f]
       · simp [hb.2 (d+1) (by omega),hz1]
       · intro j hj; simp [Function.update_of_ne (by omega : j ≠ d+1),hb.2 j (by omega),hzf j hj])
   rw [cnt] at main
   exact ⟨main.1,main.2.2⟩
end W
end Compact.WS
end

-- WSBound
section
/- Polynomial work bounds for word-stream programs. -/
namespace Compact.WS
open Compact.Reg Polynomial
abbrev Poly := Polynomial Nat
theorem mono (p : Poly) {i j : Nat} (h : i ≤ j) : p.eval i ≤ p.eval j := by
 induction p using Polynomial.induction_on' with
 | add _ _ ha hb => simpa using Nat.add_le_add ha hb
 | monomial n c => simp only [Polynomial.eval_monomial]; gcongr

/-- Two tiers: environment values stay below `a`, scratch below `m`. Values
written are bounded by `p a`; work grows by at most `p (a+m)`. -/
def ELim (e : E α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 e.val x (s.reg ∘ ref) ≤ p.eval a ∧ (∀ j, ((e.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧
 ((e.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

def WLim (w : W α) (p : Poly) : Prop := ∀ x ref d (s : S Nat) a m, (∀ j, ref j < d) → x.length ≤ a →
 (∀ j, s.reg (ref j) ≤ a) → (∀ j, s.reg j ≤ m) →
 (∀ j, ((w.code ref d).exec x s).reg j ≤ max m (p.eval a)) ∧ ((w.code ref d).exec x s).work ≤ s.work + p.eval (a+m)

theorem combine_work (op : Op) (d x) (u : S Nat) : ((op.combine d).exec x u).work ≤ u.work + 3 + u.reg d + 3*u.reg (d+1) + 3*u.reg (d+2) + 3*(u.reg (d+1)*u.reg (d+2)) := by
 cases op <;> simp [Op.combine,P.exec,copy_exec,acc_exec,minus_exec,madd_exec,S.put,Function.update_of_ne (show d+1 ≠ d by omega),Function.update_of_ne (show d+2 ≠ d by omega)] <;> nlinarith

theorem upd_le {f : Nat → Nat} {M v : Nat} (h : ∀ j, f j ≤ M) (hv : v ≤ M) (d j : Nat) : Function.update f d v j ≤ M := by
 by_cases e : j = d
 · subst e; simpa using hv
 · rw [Function.update_of_ne e]; exact h j

theorem op_le (op : Op) {u v U V : Nat} (hu : u ≤ U) (hv : v ≤ V) : op.eval u v ≤ U + V + U*V := by
 have := Nat.mul_le_mul hu hv
 cases op <;> simp only [Op.eval,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] <;> omega

theorem sum_step (x) (v : S Nat) (d : Nat) :
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg d = v.reg d + v.reg (d+3) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg (d+2) = v.reg (d+2) + 1 ∧
  (∀ j, j ≠ d → j ≠ d+2 → (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).reg j = v.reg j) ∧
  (((P.seq (acc d (d+3)) (.inc (d+2))).exec x v).tick 1).work = v.work + 3 + 3*v.reg (d+3) := by
 simp only [P.exec, acc_exec, S.put, S.tick]
 refine ⟨?_,?_,fun j h1 h2 => ?_,?_⟩
 · rw [Function.update_of_ne (by omega : d ≠ d+2), Function.update_self]
 · rw [Function.update_self, Function.update_of_ne (by omega : d+2 ≠ d)]
 · rw [Function.update_of_ne h2, Function.update_of_ne h1]
 · omega

theorem zero2 (x) (t : S Nat) (d : Nat) :
  (∀ j, ((P.zero (d+2)).exec x ((P.zero d).exec x t)).reg j = if j = d ∨ j = d+2 then 0 else t.reg j) ∧
  ((P.zero (d+2)).exec x ((P.zero d).exec x t)).work = t.work + 2 + t.reg d + t.reg (d+2) := by
 simp only [P.exec, S.put]
 refine ⟨fun j => ?_,?_⟩
 · simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
 · rw [Function.update_of_ne (by omega : d+2 ≠ d)]; omega

noncomputable def sumK (pn pb : Poly) : Poly := pn + pn*pb.comp (X+pn) + pb.comp (X+pn)
noncomputable def sumP (pn pb : Poly) : Poly := 3+2*X+4*pn+sumK pn pb+pn*(pb.comp (X+pn+sumK pn pb)+3*pb.comp (X+pn)+3)
noncomputable def rangeK (pn pb : Poly) : Poly := pn + pb.comp (X+pn)
noncomputable def rangeP (pn pb : Poly) : Poly := 3+2*X+4*pn+rangeK pn pb+pn*(pb.comp (X+pn+rangeK pn pb)+2)

theorem E.bound (e : E α) : ∃ p, ELim e p := by
 induction e with
 | var c =>
   refine ⟨3+3*X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,copy_exec x s (Nat.ne_of_lt (hr c)),E.val,Function.comp_apply]
   have := hv c; have := hm d; have := hm (ref c)
   simp only [eval_add,eval_mul,eval_X,eval_ofNat]
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | const n =>
   refine ⟨C (n+1)+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,bump_exec,E.val,eval_add,eval_C,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | len =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X]
   have := hm d
   exact ⟨by omega,upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | read i ih =>
   obtain ⟨p,hp⟩ := ih
   refine ⟨1+X+3*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec i x ref d hr s
   have mp := mono p (show a ≤ a+m by omega)
   simp only [E.code,P.exec,S.put,E.val,eval_add,eval_one,eval_X,eval_mul,eval_ofNat] at *
   refine ⟨by split <;> omega,upd_le (fun j => (r j).trans (by omega)) (by split <;> omega) _,?_⟩
   rw [sp.1]; omega
 | bin op l r il ir =>
   obtain ⟨pl,hl'⟩ := il; obtain ⟨pr,hr'⟩ := ir
   refine ⟨3+X+4*pl+4*pr+3*(pl*pr)+pr.comp (X+pl)+pl,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   have hd2 j : ref j < d+2 := by have := hr j; omega
   obtain ⟨vl,rl,wl⟩ := hl' x ref (d+1) s a m hd1 hl hv hm
   have sl := E.code_spec l x ref (d+1) hd1 s
   unfold E.At at sl
   have hvt j : ((l.code ref (d+1)).exec x s).reg (ref j) ≤ a := by rw [sl.2.1 _ (hd1 j)]; exact hv j
   obtain ⟨vr,rr,wr⟩ := hr' x ref (d+2) _ a (max m (pl.eval a)) hd2 hl hvt rl
   have sr := E.code_spec r x ref (d+2) hd2 ((l.code ref (d+1)).exec x s)
   unfold E.At at sr
   rw [E.envEq hd1 sl.2.1] at vr sr
   have cw := combine_work op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have cs := combine_spec op d x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s))
   have u1 := (sr.2.1 (d+1) (by omega)).trans sl.1
   have vb := op_le op vl vr
   have e : (E.code ref d (E.bin op l r)).exec x s = (op.combine d).exec x ((r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s)) := rfl
   have ev : (E.bin op l r).val x (s.reg ∘ ref) = op.eval (l.val x (s.reg ∘ ref)) (r.val x (s.reg ∘ ref)) := rfl
   rw [e, cs.1, ev]
   generalize (r.code ref (d+2)).exec x ((l.code ref (d+1)).exec x s) = u at *
   generalize (l.code ref (d+1)).exec x s = t at *
   rw [u1, sr.1] at cw ⊢
   have mpl := mono pl (show a ≤ a+m by omega); have mpr := mono pr (show a ≤ a+m by omega)
   have mc := mono pr (show a + max m (pl.eval a) ≤ (a+m) + pl.eval (a+m) by omega)
   have prod := Nat.mul_le_mul (vl.trans mpl) (vr.trans mpr)
   have ud := rr d
   simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
   refine ⟨by omega,upd_le (fun j => (rr j).trans (by omega)) (by omega) _,by omega⟩
 | cond c y n ic iy ineg =>
   obtain ⟨pc,hc⟩ := ic; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have env : (((c.code ref d).exec x s).tick 1).reg ∘ ref = s.reg ∘ ref := E.envEq hr sc.2.1
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : E _) (pb : Poly) (hb : ELim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       b.val x (s.reg ∘ ref) ≤ (1+pc+py+pn+(py+pn).comp (X+pc)).eval a ∧
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨vb,rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     rw [env] at vb
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨by omega, fun j => (rb j).trans (by omega), by omega⟩
   have e : (E.code ref d (E.cond c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   have ev : (E.cond c y n).val x (s.reg ∘ ref) = if c.val x (s.reg ∘ ref) ≠ 0 then y.val x (s.reg ∘ ref) else n.val x (s.reg ∘ ref) := rfl
   rw [e, ev, ← sc.1]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | sum n b ihn ihb =>
   obtain ⟨pn,hn⟩ := ihn; obtain ⟨pb,hb⟩ := ihb
   refine ⟨sumP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   have hd1 j : ref j < d+1 := by have := hr j; omega
   obtain ⟨vn,rn,wn⟩ := hn x ref (d+1) s a m hd1 hl hv hm
   have sn := E.code_spec n x ref (d+1) hd1 s
   unfold E.At at sn
   have At := E.code_spec (E.sum n b) x ref d hr s
   unfold E.At at At
   have e : (E.code ref d (E.sum n b)).exec x s = (P.repeatN (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2))))).exec x ((P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s))) := rfl
   rw [e] at At ⊢
   rw [← At.1]
   obtain ⟨ureg,uwork⟩ := zero2 x ((n.code ref (d+1)).exec x s) d
   generalize (P.zero (d+2)).exec x ((P.zero d).exec x ((n.code ref (d+1)).exec x s)) = u at *
   generalize (n.code ref (d+1)).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + pn.eval a * B + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 3*B + 3 := ⟨_,rfl⟩
   have cnt : u.reg (d+1) = N := by rw [ureg]; simp; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j (by omega)
   have pB : pn.eval a * B ≤ pn.eval a * B := le_rfl
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+2) ref) o < d+3 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x (d+1) (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) u
     (fun k z => z.reg d ≤ k*B ∧ z.reg (d+2) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz0,hz2,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+2) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨vb,rb,wb⟩ := hb x _ (d+3) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := E.code_spec b x _ (d+3) hρ z
       unfold E.At at sb
       obtain ⟨q1,q2,q3,q4⟩ := sum_step x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z) d
       beta_reduce
       have hz' : (P.exec x (.seq (E.code (fun o => o.elim (d+2) ref) (d+3) b) (.seq (acc d (d+3)) (.inc (d+2)))) z).tick 1 = ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 := rfl
       rw [hz']
       generalize ((P.seq (acc d (d+3)) (.inc (d+2))).exec x ((E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z)).tick 1 = z' at *
       generalize (E.code (fun o => o.elim (d+2) ref) (d+3) b).exec x z = v at *
       have v3 : v.reg (d+3) ≤ B := by rw [sb.1, hB]; exact vb
       have v0 : v.reg d = z.reg d := sb.2.1 d (by omega)
       have v2 : v.reg (d+2) = z.reg (d+2) := sb.2.1 (d+2) (by omega)
       have kB : (k+1)*B ≤ pn.eval a * B := Nat.mul_le_mul_right _ (by omega)
       have kB' : (k+1)*B = k*B + B := Nat.succ_mul k B
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       have mb := mono pb (show a + pn.eval a + M ≤ a + pn.eval a + M from le_rfl)
       refine ⟨by omega,by omega,fun j hj => ?_,fun j => ?_,?_⟩
       · rw [q3 j (by omega) (by omega), sb.2.1 j (by omega)]; exact hzf j hj
       · by_cases h0 : j = d
         · subst h0; omega
         · by_cases h2 : j = d+2
           · subst h2; omega
           · rw [q3 j h0 h2]; have := rb j; omega
       · rw [q4]; have := Nat.mul_le_mul_left 3 v3; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨m0,_,_,mr,mw⟩ := main
   rw [cnt] at m0 mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have mK : pn.eval a + pn.eval a * B + B ≤ (sumK pn pb).eval (a+m) := by
     have := Nat.mul_le_mul mn mA
     simp only [sumK,eval_add,eval_mul,eval_comp,eval_X]; rw [hB]; omega
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (sumK pn pb).eval (a+m)) + 3*pb.eval ((a+m) + pn.eval (a+m)) + 3 by omega)
   have NB := Nat.mul_le_mul_right B vn
   have t0 := rn d; have t2 := rn (d+2)
   have kA : (sumK pn pb).eval a = pn.eval a + pn.eval a * B + B := by simp [sumK, hB]
   have mS := mono (sumK pn pb) (show a ≤ a+m by omega)
   simp only [sumP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   refine ⟨by omega,fun j => (mr j).trans (by omega),by omega⟩


theorem W.bound (w : W α) : ∃ p, WLim w p := by
 induction w with
 | nil =>
   refine ⟨1+X,fun x ref d s a m hr hl hv hm => ?_⟩
   simp only [W.code,P.exec,S.put,eval_add,eval_one,eval_X]; have := hm d
   exact ⟨upd_le (fun j => (hm j).trans (le_max_left _ _)) (by omega) _,by omega⟩
 | word e =>
   obtain ⟨p,hp⟩ := E.bound e
   refine ⟨1+2*p,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨v,r,w⟩ := hp x ref d s a m hr hl hv hm
   have sp := E.code_spec e x ref d hr s
   unfold E.At at sp
   have mp := mono p (show a ≤ a+m by omega)
   have e1 : (W.code ref d (W.word e)).exec x s = ⟨((e.code ref d).exec x s).reg,((e.code ref d).exec x s).words++[((e.code ref d).exec x s).reg d],((e.code ref d).exec x s).work+(1+((e.code ref d).exec x s).reg d)⟩ := rfl
   rw [e1]; simp only [eval_add,eval_one,eval_mul,eval_ofNat]
   rw [sp.1]
   exact ⟨fun j => (r j).trans (by omega),by omega⟩
 | cat a b ia ib =>
   obtain ⟨pa,ha⟩ := ia; obtain ⟨pb,hb⟩ := ib
   refine ⟨pa+pb+pb.comp (X+pa),fun x ref d s a' m hr hl hv hm => ?_⟩
   obtain ⟨r1,w1⟩ := ha x ref d s a' m hr hl hv hm
   have s1 := W.code_spec a x ref d hr s
   unfold W.At at s1
   have env j : ((W.code ref d a).exec x s).reg (ref j) ≤ a' := by rw [s1.2 _ (hr j)]; exact hv j
   obtain ⟨r2,w2⟩ := hb x ref d _ a' _ hr hl env r1
   have mpa := mono pa (show a' ≤ a'+m by omega)
   have mc := mono pb (show a' + max m (pa.eval a') ≤ (a'+m) + pa.eval (a'+m) by omega)
   have e1 : (W.code ref d (W.cat a b)).exec x s = (W.code ref d b).exec x ((W.code ref d a).exec x s) := rfl
   rw [e1]; simp only [eval_add,eval_comp,eval_X]
   exact ⟨fun j => (r2 j).trans (by omega),by omega⟩
 | guard c y n iy ineg =>
   obtain ⟨pc,hc⟩ := E.bound c; obtain ⟨py,hy⟩ := iy; obtain ⟨pn,hn⟩ := ineg
   refine ⟨1+pc+py+pn+(py+pn).comp (X+pc),fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vc,rc,wc⟩ := hc x ref d s a m hr hl hv hm
   have sc := E.code_spec c x ref d hr s
   unfold E.At at sc
   have hvt j : (((c.code ref d).exec x s).tick 1).reg (ref j) ≤ a := by simp only [S.tick]; rw [sc.2.1 _ (hr j)]; exact hv j
   have mpc := mono pc (show a ≤ a+m by omega)
   have key (b : W _) (pb : Poly) (hb : WLim b pb) (lb : ∀ z, pb.eval z ≤ py.eval z + pn.eval z) :
       (∀ j, ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).reg j ≤ max m ((1+pc+py+pn+(py+pn).comp (X+pc)).eval a)) ∧
       ((b.code ref d).exec x (((c.code ref d).exec x s).tick 1)).work ≤ s.work + (1+pc+py+pn+(py+pn).comp (X+pc)).eval (a+m) := by
     obtain ⟨rb,wb⟩ := hb x ref d _ a (max m (pc.eval a)) hr hl hvt (by simpa [S.tick] using rc)
     have m1 := mono py (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have m2 := mono pn (show a + max m (pc.eval a) ≤ (a+m) + pc.eval (a+m) by omega)
     have l1 := lb a; have l2 := lb (a + max m (pc.eval a))
     have tw : (((c.code ref d).exec x s).tick 1).work = ((c.code ref d).exec x s).work + 1 := rfl
     simp only [eval_add,eval_one,eval_comp,eval_X]
     exact ⟨fun j => (rb j).trans (by omega), by omega⟩
   have e : (W.code ref d (W.guard c y n)).exec x s = if ((c.code ref d).exec x s).reg d ≠ 0 then (y.code ref d).exec x (((c.code ref d).exec x s).tick 1) else (n.code ref d).exec x (((c.code ref d).exec x s).tick 1) := rfl
   rw [e]
   split
   · exact key y py hy (fun z => by omega)
   · exact key n pn hn (fun z => by omega)
 | range n b ib =>
   obtain ⟨pn,hn⟩ := E.bound n; obtain ⟨pb,hb⟩ := ib
   refine ⟨rangeP pn pb,fun x ref d s a m hr hl hv hm => ?_⟩
   obtain ⟨vn,rn,wn⟩ := hn x ref d s a m hr hl hv hm
   have sn := E.code_spec n x ref d hr s
   unfold E.At at sn
   have e : (W.code ref d (W.range n b)).exec x s = (P.repeatN d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1)))).exec x ((P.zero (d+1)).exec x ((n.code ref d).exec x s)) := rfl
   rw [e]
   have ureg j : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).reg j = if j = d+1 then 0 else ((n.code ref d).exec x s).reg j := by
     simp only [P.exec,S.put,Function.update_apply]
   have uwork : ((P.zero (d+1)).exec x ((n.code ref d).exec x s)).work = ((n.code ref d).exec x s).work + 1 + ((n.code ref d).exec x s).reg (d+1) := by
     simp only [P.exec,S.put]; omega
   generalize (P.zero (d+1)).exec x ((n.code ref d).exec x s) = u at *
   generalize (n.code ref d).exec x s = t at *
   obtain ⟨N,hN⟩ : ∃ N, N = n.val x (s.reg ∘ ref) := ⟨_,rfl⟩
   rw [← hN] at vn sn
   obtain ⟨B,hB⟩ : ∃ B, B = pb.eval (a + pn.eval a) := ⟨_,rfl⟩
   obtain ⟨M,hM⟩ : ∃ M, M = max m (pn.eval a + B) := ⟨_,rfl⟩
   obtain ⟨c,hc⟩ : ∃ c, c = pb.eval (a + pn.eval a + M) + 2 := ⟨_,rfl⟩
   have cnt : u.reg d = N := by rw [ureg, if_neg (by omega)]; exact sn.1
   have hu j (hj : j < d) : u.reg j = s.reg j := by rw [ureg, if_neg (by omega)]; exact sn.2.1 j hj
   have ur j : u.reg j ≤ M := by
     rw [ureg]; split_ifs
     · omega
     · have := rn j; omega
   have hρ (o : Option _) : (fun o => o.elim (d+1) ref) o < d+2 := by cases o <;> simp <;> first | omega | (have := hr ‹_›; omega)
   have main := loop x d (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) u
     (fun k z => z.reg (d+1) = k ∧ (∀ j < d, z.reg j = s.reg j) ∧ (∀ j, z.reg j ≤ M) ∧ z.work ≤ u.work + (1+N) + k*c)
     ⟨by simp [S.tick,ureg],fun j hj => by simpa [S.tick] using hu j hj,fun j => by simpa [S.tick] using ur j,by simp [S.tick,cnt]⟩
     (by
       intro k z hk ⟨hz1,hzf,hzr,hzw⟩
       rw [cnt] at hk
       have env (o : Option _) : z.reg ((fun o => o.elim (d+1) ref) o) ≤ a + pn.eval a := by
         cases o with
         | none => simp only [Option.elim]; omega
         | some j => simp only [Option.elim]; rw [hzf _ (hr j)]; have := hv j; omega
       obtain ⟨rb,wb⟩ := hb x _ (d+2) z (a + pn.eval a) M hρ (by omega) env hzr
       have sb := W.code_spec b x _ (d+2) hρ z
       unfold W.At at sb
       beta_reduce
       have hz' : (P.exec x (.seq (W.code (fun o => o.elim (d+1) ref) (d+2) b) (.inc (d+1))) z).tick 1 = ⟨Function.update ((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1) (((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).reg (d+1)+1),((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).words,((W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z).work+1+1⟩ := rfl
       rw [hz']
       generalize (W.code (fun o => o.elim (d+1) ref) (d+2) b).exec x z = v at *
       have v1 : v.reg (d+1) = z.reg (d+1) := sb.2 (d+1) (by omega)
       have kc : (k+1)*c = k*c + c := Nat.succ_mul k c
       refine ⟨by simp [v1,hz1],fun j hj => ?_,fun j => ?_,?_⟩
       · simp only [Function.update_apply]; rw [if_neg (by omega), sb.2 j (by omega)]; exact hzf j hj
       · simp only [Function.update_apply]; split_ifs
         · omega
         · have := rb j; omega
       · simp only; rw [kc, hc]; rw [hc] at hzw; omega)
   obtain ⟨_,_,mr,mw⟩ := main
   rw [cnt] at mw
   have mn := mono pn (show a ≤ a+m by omega)
   have mA := mono pb (show a + pn.eval a ≤ (a+m) + pn.eval (a+m) by omega)
   have kA : (rangeK pn pb).eval a = pn.eval a + B := by simp [rangeK, hB]
   have mS := mono (rangeK pn pb) (show a ≤ a+m by omega)
   have mG := mono pb (show a + pn.eval a + M ≤ (a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m) by omega)
   have cN := Nat.mul_le_mul (vn.trans mn) (show c ≤ pb.eval ((a+m) + pn.eval (a+m) + (rangeK pn pb).eval (a+m)) + 2 by omega)
   have t1 := rn (d+1)
   simp only [rangeP,eval_add,eval_mul,eval_comp,eval_X,eval_ofNat] at cN ⊢
   exact ⟨fun j => (mr j).trans (by omega),by omega⟩
end Compact.WS
end

-- OAI.Computability.UniqueGames.Model
section

namespace OAI

namespace UniqueGamesTheorem.Foundations.Target

/-- Finite forward and inverse tables make totality and invertibility explicit.
An eventual external encoding only needs to serialize the forward table. -/
structure PermutationTable (alphabet : Nat) where
  images : Vector (Fin alphabet) alphabet
  inverseImages : Vector (Fin alphabet) alphabet
  leftInverse : ∀ label : Fin alphabet, inverseImages[images[label]] = label
  rightInverse : ∀ label : Fin alphabet, images[inverseImages[label]] = label

structure Constraint (vertices alphabet : Nat) where
  source : Fin vertices
  target : Fin vertices
  permutation : PermutationTable alphabet

def Constraint.satisfied {n q : Nat} (constraint : Constraint n q)
    (labeling : Fin n → Fin q) : Bool :=
  decide (constraint.permutation.images[labeling constraint.source] = labeling constraint.target)

/-- Constraint occurrences are list entries, so repeated parallel edges retain
their multiplicity. No weights are hidden in this representation. -/
structure Instance (alphabet : Nat) where
  vertices : Nat
  constraints : List (Constraint vertices alphabet)
  nonempty : constraints ≠ []

def countSatisfied {n q : Nat} (labeling : Fin n → Fin q) :
    List (Constraint n q) → Nat
  | [] => 0
  | constraint :: rest =>
      (if constraint.satisfied labeling then 1 else 0) + countSatisfied labeling rest

end UniqueGamesTheorem.Foundations.Target

namespace UniqueGamesTheorem.BinaryFormula

open UniqueGamesTheorem.Foundations

structure Literal where
  name : Nat
  positive : Bool
  deriving DecidableEq

def Literal.eval (literal : Literal) (assignment : Nat → Bool) : Bool :=
  if literal.positive then assignment literal.name else !(assignment literal.name)

abbrev Clause := Vector Literal 3

def Clause.eval (clause : Clause) (assignment : Nat → Bool) : Bool :=
  (clause[0].eval assignment || clause[1].eval assignment) || clause[2].eval assignment

/-- An ordinary conjunction of three-slot clauses with sparse variable names.
Repeated names and repeated literals are permitted in every clause. -/
structure Formula where
  clauses : List Clause

def Formula.Satisfiable (F : Formula) : Prop :=
  ∃ assignment : Nat → Bool, ∀ clause ∈ F.clauses, clause.eval assignment = true

end UniqueGamesTheorem.BinaryFormula

namespace UniqueGamesTheorem.BinaryEncoding

open BinaryFormula

def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

def parseFrame : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (bits, trailing) ← parseFrame rest
      return (b :: bits, trailing)
  | _ => none

/-- Equality with the canonical digits rejects alternate padded encodings. -/
def parseName (input : List Bool) : Option (Nat × List Bool) := do
  let (digits, rest) ← parseFrame input
  let name := bitsValue digits
  if digits = name.bits then some (name, rest) else none

def parseLiteral : List Bool → Option (Literal × List Bool)
  | sign :: input => do
      let (name, rest) ← parseName input
      return (⟨name, sign⟩, rest)
  | [] => none

def parseClause (input : List Bool) : Option (Clause × List Bool) := do
  let (a, input) ← parseLiteral input
  let (b, input) ← parseLiteral input
  let (c, rest) ← parseLiteral input
  return (#v[a, b, c], rest)

/-- Fuel bounds the number of clause iterations, not the size of any name. -/
def parseClauses : Nat → List Bool → Option (List Clause × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: input => do
      let (clause, input) ← parseClause input
      let (clauses, rest) ← parseClauses fuel input
      return (clause :: clauses, rest)
  | _ + 1, [] => none

def decodeFormula (input : List Bool) : Option Formula := do
  let (clauses, rest) ← parseClauses (input.length + 1) input
  if rest = [] then some ⟨clauses⟩ else none

end UniqueGamesTheorem.BinaryEncoding

namespace UniqueGamesTheorem.BinaryLanguage

open UniqueGamesTheorem.Foundations

def language (input : List Bool) : Prop :=
  ∃ formula, BinaryEncoding.decodeFormula input = some formula ∧ formula.Satisfiable

end UniqueGamesTheorem.BinaryLanguage

namespace UniqueGamesTheorem.Integration.BinaryLinear

abbrev F2 := ZMod 2

abbrev Vector (n : Nat) := Fin n → F2

end UniqueGamesTheorem.Integration.BinaryLinear

namespace UniqueGamesTheorem.Integration.TranslationTarget

open UniqueGamesTheorem.Foundations
open Target

def IsTranslationInstance {q s : Nat} (coordinates : Fin q ≃ BinaryLinear.Vector s)
    (g : Instance q) : Prop :=
  ∀ constraint ∈ g.constraints, ∃ shift : BinaryLinear.Vector s,
    ∀ label : Fin q,
      coordinates (constraint.permutation.images[label]) = coordinates label + shift

end UniqueGamesTheorem.Integration.TranslationTarget

namespace UniqueGamesTheorem.Foundations.Complexity

def encodeWord (n : Nat) : List Bool := List.replicate n true ++ [false]

def encodeWords : List Nat → List Bool
  | [] => []
  | n :: ns => encodeWord n ++ encodeWords ns

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity

open Target

def tableWords {q : Nat} (table : PermutationTable q) : List Nat :=
  table.images.toList.map Fin.val

def constraintWords {n q : Nat} (constraint : Constraint n q) : List Nat :=
  [constraint.source.val, constraint.target.val] ++ tableWords constraint.permutation

def gameWords {q : Nat} (game : Instance q) : List Nat :=
  [game.vertices, q, game.constraints.length] ++ game.constraints.flatMap constraintWords

def gameBits {q : Nat} (game : Instance q) : List Bool := encodeWords (gameWords game)

end UniqueGamesTheorem.Foundations.Complexity

namespace UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

open Turing

/-- Every physical tape has a finite alphabet. Together with `M.kFin`, this
also makes the disjoint union of all physical tape alphabets finite. -/
def FiniteAlphabet (M : FinTM2) : Prop := ∀ k, Finite (M.Γ k)

end UniqueGamesTheorem.Foundations.Complexity.MachineFiniteAlphabet

namespace UniqueGamesTheorem.Explicit.MachineOutputContract

open UniqueGamesTheorem.Foundations
open Target
open scoped BigOperators

/-- A canonical orientation from the false side to the true side. Injectivity
is on occurrence indices, so two distinct list entries cannot be parallel even
when their constraint tables are different. -/
structure SimpleBipartite {q : Nat} (game : Instance q) where
  side : Fin game.vertices → Bool
  sourceSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].source = false
  targetSide : ∀ i : Fin game.constraints.length,
    side game.constraints[i].target = true
  endpoints_injective : Function.Injective (fun i : Fin game.constraints.length =>
    (game.constraints[i].source, game.constraints[i].target))

/-- Every parameter, coordinate identification, program, and polynomial is
fixed before the input quantifier. The identity input encoding measures runtime
in the original raw bit length, including sparse binary variable names. -/
structure BinaryGapReduction (ε δ : ℝ) where
  alphabet : Nat
  alphabetAtLeastTwo : 2 ≤ alphabet
  dimension : Nat
  dimensionPositive : 1 ≤ dimension
  coordinates : Fin alphabet ≃ Integration.BinaryLinear.Vector dimension
  construct : List Bool → Instance alphabet
  simpleBipartite : ∀ input, SimpleBipartite (construct input)
  translations : ∀ input,
    Integration.TranslationTarget.IsTranslationInstance coordinates (construct input)
  computation : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    Complexity.gameBits construct
  finiteAlphabet : Complexity.MachineFiniteAlphabet.FiniteAlphabet computation.tm
  completeness : ∀ input, BinaryLanguage.language input →
    ∃ labeling, 1 - ε ≤
      (countSatisfied labeling (construct input).constraints : ℝ) /
        (construct input).constraints.length
  soundness : ∀ input, ¬BinaryLanguage.language input →
    ∀ labeling, (countSatisfied labeling (construct input).constraints : ℝ) /
      (construct input).constraints.length ≤ δ

end UniqueGamesTheorem.Explicit.MachineOutputContract

end OAI
end

-- Bridge
section
/- Bridge: a word-stream program over the input bits yields a polynomial-time
FinTM2 certificate for any function whose output is a word list. -/
namespace Compact.WS
open Compact.Reg Cmd Phys Polynomial Turing
abbrev bpWords := OAI.BinPackingGames.Foundations.Complexity.encodeWords
abbrev ugWords := OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords

theorem bp_ug (ws : List Nat) : bpWords ws = ugWords ws := by
 induction ws with
 | nil => rfl
 | cons n ns ih =>
   simp only [bpWords, ugWords, OAI.BinPackingGames.Foundations.Complexity.encodeWords,
     OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords] at *
   rw [ih]; rfl

/-- `Compact.Reg.realize` with an arbitrary input encoding (same proof). -/
noncomputable def realizeG {K : Type} [DecidableEq K] [Fintype K] (p : P K) {A B : Type}
 (ea : A → List Bool) (F : A → B) (enc : B → List Bool) (T : Polynomial Nat)
 (words : ∀ a, bpWords (p.exec (ea a) S.init).words = enc (F a))
 (cost : ∀ a, (p.exec (ea a) S.init).work ≤ T.eval (ea a).length) : TM2ComputableInPolyTime ea enc F := by
 let N := p.depth
 let B := compile (Phys.base K N) p N le_rfl le_rfl
 let i : J K N := io 0
 let a : J K N := io 1
 let o : J K N := io 2
 let q := Cleanup.finish B.code a o
 let z : Polynomial Nat := 20*T
 let v : Polynomial Nat := X+z
 let u : Polynomial Nat := z+C ((Cleanup.others a).length+1)*(2*v+1)+(4*v+1)
 apply Cmd.realizes q i o ea enc F u
 intro y
 set x := ea y with hx
 obtain ⟨n,r,hn⟩ := B.sound x (fun _ => 0) S.init (by simp)
 have start : Phys.repr x (fun _ : Fin N => 0) (S.init : S K) = singleStack i x := by
   funext j; rcases j with k|(l|(u|v))
   · rfl
   · rfl
   · fin_cases u <;> rfl
   · rfl
 change Run _ (Phys.repr x (fun _ : Fin N => 0) S.init) (Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init)) _ at r
 rw [start] at r
 have out : Phys.repr x (fun _ : Fin N => 0) (p.exec x S.init) a = (enc (F y)).reverse := by change (bpWords _).reverse = _; rw [words]
 obtain ⟨m,r',hm⟩ := Cleanup.finishRun (o:=o) (by simp [a,o] : a ≠ o) r out
 refine ⟨m,r',hm.trans ?_⟩
 have nle : n ≤ z.eval x.length := by
   change 0*20+n ≤ (p.exec x S.init).work*20 at hn
   have hc := cost y; rw [← hx] at hc; simp [z]; omega
 simp only [u,eval_add,eval_mul,eval_C,eval_ofNat,eval_one,v,eval_X]
 gcongr

/-- Main bridge: a closed word stream whose emitted words encode `eb (f a)`. -/
noncomputable def ofW (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B)
 (h : ∀ a, ugWords (w.eval (ea a) Empty.elim) = eb (f a)) : TM2ComputableInPolyTime ea eb f :=
 let p := W.code Empty.elim 0 w
 realizeG p.finite ea f eb (W.bound w).choose
  (fun a => by
    rw [P.finite_exec]
    have hs := W.code_spec w (ea a) Empty.elim 0 (fun j => nomatch j) S.init
    change bpWords ((p.exec (ea a) S.init).words) = _
    have e : ((S.init : S Nat).reg ∘ (Empty.elim : Empty → Nat)) = Empty.elim := funext (fun j => nomatch j)
    rw [hs.1, bp_ug, e, ← h a]; rfl)
  (fun a => by
    rw [P.finite_exec]
    have hb := (W.bound w).choose_spec (ea a) Empty.elim 0 S.init (ea a).length 0 (fun j => nomatch j) le_rfl (fun j => nomatch j) (fun j => by simp [S.init])
    change (p.exec (ea a) S.init).work ≤ _
    simpa [S.init] using hb.2)
theorem ofW_finite (w : W Empty) {A B : Type} (ea : A → List Bool) (eb : B → List Bool) (f : A → B) (h) :
  ∀ k, Finite ((ofW w ea eb f h).tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)
end Compact.WS
end

-- Words
section
/- Random access to the k-th unary word of the input, and finite tables. -/
namespace Compact.WS
open Compact.Reg Turing

namespace E
def rename {α β : Type} (f : α → β) : E α → E β
 | .var a => .var (f a) | .const n => .const n | .len => .len | .read i => .read (rename f i)
 | .bin op a b => .bin op (rename f a) (rename f b) | .cond c y n => .cond (rename f c) (rename f y) (rename f n)
 | .sum n b => .sum (rename f n) (rename (Option.map f) b)

theorem val_rename {α β : Type} (f : α → β) (e : E α) (x) (v : β → Nat) : (e.rename f).val x v = e.val x (v ∘ f) := by
 induction e generalizing β with
 | var a => rfl
 | const n => rfl
 | len => rfl
 | read i ih => simp only [rename,val,ih]
 | bin op a b ia ib => simp only [rename,val,ia,ib]
 | cond c y n ic iy ineg => simp only [rename,val,ic,iy,ineg]
 | sum n b ihn ihb =>
   simp only [rename,val,ihn,ihb]
   apply Finset.sum_congr rfl; intro j _; congr 1; funext o; cases o <;> rfl

def notE (e : E α) : E α := .bin .sub (.const 1) e
def eqE (a b : E α) : E α := .cond (.bin .add (.bin .sub a b) (.bin .sub b a)) (.const 0) (.const 1)
@[simp] theorem val_eqE (a b : E α) (x v) : (eqE a b).val x v = if a.val x v = b.val x v then 1 else 0 := by
 show (if (a.val x v - b.val x v) + (b.val x v - a.val x v) ≠ 0 then 0 else 1) = _
 split_ifs <;> omega
/-- Number of `false` bits strictly before position `j`. -/
def zerosE (j : E α) : E α := .sum j (notE (.read (.var none)))
/-- The `k`-th zero-delimited unary word of the input. -/
def wordE (k : E α) : E α := .sum .len (.bin .mul (.read (.var none)) (eqE (zerosE (.var none)) (k.rename some)))
end E

def bitv (x : List Bool) (j : Nat) : Nat := if x[j]?.getD false then 1 else 0
def zb (x : List Bool) (j : Nat) : Nat := ∑ i ∈ Finset.range j, (1 - bitv x i)
def cntW (x : List Bool) (k : Nat) : Nat := ∑ j ∈ Finset.range x.length, bitv x j * (if zb x j = k then 1 else 0)

theorem val_wordE (k : E α) (x v) : (E.wordE k).val x v = cntW x (k.val x v) := by
 simp only [E.wordE,E.zerosE,E.notE,E.val,E.val_eqE,E.val_rename,Op.eval,cntW,zb,bitv]
 rfl

theorem zb_cons (b : Bool) (x : List Bool) (j : Nat) : zb (b :: x) (j+1) = zb x j + (if b then 0 else 1) := by
 simp only [zb, Finset.sum_range_succ']
 congr 1; cases b <;> rfl

theorem cntW_true (x : List Bool) (k : Nat) : cntW (true :: x) k = (if k = 0 then 1 else 0) + cntW x k := by
 unfold cntW
 rw [List.length_cons, Finset.sum_range_succ']
 have h0 : zb (true :: x) 0 = 0 := rfl
 have b0 : bitv (true :: x) 0 = 1 := rfl
 rw [h0, b0, Nat.add_comm]
 congr 1
 · by_cases hk : k = 0
   · subst hk; simp
   · rw [if_neg (Ne.symm hk), if_neg hk]
 · apply Finset.sum_congr rfl; intro j _
   rw [zb_cons]; rfl

theorem cntW_false (x : List Bool) (k : Nat) : cntW (false :: x) k = if k = 0 then 0 else cntW x (k-1) := by
 simp only [cntW, List.length_cons, Finset.sum_range_succ']
 have : bitv (false :: x) 0 = 0 := rfl
 rw [this, Nat.zero_mul, Nat.add_zero]
 simp only [zb_cons, Bool.false_eq_true, if_false]
 split_ifs with hk
 · apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]; simp
 · apply Finset.sum_congr rfl; intro j _
   have : bitv (false :: x) (j+1) = bitv x j := rfl
   rw [this]; congr 1; congr 1; apply propext; omega

theorem cntW_rep (n : Nat) (x : List Bool) (k : Nat) : cntW (List.replicate n true ++ x) k = (if k = 0 then n else 0) + cntW x k := by
 induction n with
 | zero => simp
 | succ n ih => rw [List.replicate_succ, List.cons_append, cntW_true, ih]; split_ifs <;> omega

theorem cntW_words (ws : List Nat) (k : Nat) : cntW (ugWords ws) k = ws.getD k 0 := by
 induction ws generalizing k with
 | nil => simp [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, cntW]
 | cons n ns ih =>
   simp only [ugWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords, OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord, List.append_assoc, List.singleton_append] at ih ⊢
   rw [cntW_rep, cntW_false]
   cases k with
   | zero => simp
   | succ k => simp [ih]

/-- Finite lookup table indexed by an expression. -/
def tabAux (i : E α) : Nat → List Nat → E α
 | _, [] => .const 0
 | off, a :: r => .cond (E.eqE i (.const off)) (.const a) (tabAux i (off+1) r)
def tab (l : List Nat) (i : E α) : E α := tabAux i 0 l

theorem val_tabAux (i : E α) (x v) (l : List Nat) (off : Nat) (h : off ≤ i.val x v) :
  (tabAux i off l).val x v = l.getD (i.val x v - off) 0 := by
 induction l generalizing off with
 | nil => simp [tabAux, E.val]
 | cons a r ih =>
   simp only [tabAux, E.val, E.val_eqE]
   by_cases e : i.val x v = off
   · simp [e]
   · rw [if_neg (by simp [e]), ih (off+1) (by omega)]
     obtain ⟨d, hd⟩ : ∃ d, i.val x v - off = d + 1 := ⟨i.val x v - off - 1, by omega⟩
     rw [hd, show i.val x v - (off+1) = d by omega]; simp

theorem val_tab (l : List Nat) (i : E α) (x v) : (tab l i).val x v = l.getD (i.val x v) 0 := by
 unfold tab; simpa using val_tabAux i x v l 0 (Nat.zero_le _)

end Compact.WS
end

-- MatrixShape
section
/- Matrix shape pass. Compiler: Compact.WS, adapted from OpenAI 3344da59. -/
namespace MatrixShape
open Compact.WS Turing
private def nextIx : E (Option α) := .bin .add (.var none) (.const 1)
def dim : E α := .sum .len (.cond (.bin .sub (.bin .mul nextIx nextIx) .len) (.const 0) (.const 1))
theorem dim_ok (x : List Bool) (env : α → Nat) : dim.val x env = x.length.sqrt := by
 change (∑ j ∈ Finset.range x.length, if (j+1)*(j+1)-x.length ≠ 0 then 0 else 1) = _
 have h (j : Nat) : (if (j+1)*(j+1)-x.length ≠ 0 then 0 else 1 : Nat) = if j < x.length.sqrt then 1 else 0 := by
   have := Nat.le_sqrt (m := j+1) (n := x.length)
   split_ifs <;> omega
 simp_rw [h]; rw [← Finset.sum_filter]
 have hf : (Finset.range x.length).filter (fun j => j < x.length.sqrt) = Finset.range x.length.sqrt := by
   ext i; simp only [Finset.mem_filter,Finset.mem_range]; exact and_iff_right_of_imp (fun hi => lt_of_lt_of_le hi (Nat.sqrt_le_self _))
 simp [hf]
def valid : E α := E.eqE .len (.bin .mul dim dim)
def shape (x : List Bool) : List Nat := [x.length.sqrt, if x.length = x.length.sqrt*x.length.sqrt then 1 else 0]
def prog : W Empty := .cat (.word dim) (.word valid)
theorem output (x : List Bool) : prog.eval x Empty.elim = shape x := by simp [shape,prog,W.eval,valid,E.val,dim_ok,Op.eval]
noncomputable def machine : TM2ComputableInPolyTime id ugWords shape := ofW prog id ugWords shape (fun x => congrArg ugWords (output x))
theorem finite (k) : Finite (machine.tm.Γ k) := inferInstanceAs (Finite Bool)
end MatrixShape
end

-- MatrixSerialize
section
/- Binary formula and decoder adapted from OpenAI math 3344da59. -/
namespace UGBridge.SAT
open OAI.UniqueGamesTheorem.BinaryFormula OAI.UniqueGamesTheorem.BinaryEncoding
open OAI.UniqueGamesTheorem.BinaryLanguage

def frame : List Bool → List Bool
  | [] => [false]
  | b::bs => true :: b :: frame bs

theorem unframe (xs rest) : parseFrame (frame xs ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [frame, parseFrame, ih]

theorem digits (n : Nat) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, bitsValue, ih]

def lit (l : Literal) := l.positive :: frame l.name.bits

theorem unlit (l : Literal) (rest) : parseLiteral (lit l ++ rest) = some (l, rest) := by
  cases l; simp [lit, parseLiteral, parseName, unframe, digits]

def clause (v : Clause) := lit v[0] ++ lit v[1] ++ lit v[2]

theorem unclause (v : Clause) (rest) : parseClause (clause v ++ rest) = some (v,rest) := by
  have h : #v[v[0],v[1],v[2]] = v := by ext i hi; interval_cases i <;> rfl
  simp [clause, parseClause, List.append_assoc, unlit, h]

def body : List Clause → List Bool
  | [] => [false]
  | v::cs => true :: (clause v ++ body cs)

theorem unbody (cs) (n : Nat) (h : cs.length < n) : parseClauses n (body cs) = some (cs,[]) := by
  induction cs generalizing n with
  | nil => cases n <;> simp_all [body,parseClauses]
  | cons v cs ih =>
    cases n with
    | zero => omega
    | succ n => simp [body, parseClauses, unclause, ih n (by simpa using h)]

theorem length_body (cs : List Clause) : cs.length ≤ (body cs).length := by
  induction cs with
  | nil => simp
  | cons v cs ih => simp [body]; omega

theorem decoded (f : Formula) : decodeFormula (body f.clauses) = some f := by
  cases f with
  | mk cs => simp [decodeFormula, unbody cs _ (Nat.lt_succ_of_le (length_body cs))]

theorem language_body (f : Formula) : language (body f.clauses) ↔ f.Satisfiable := by
  simp [language, decoded]
end UGBridge.SAT
namespace MatrixSAT
open OAI.UniqueGamesTheorem.BinaryFormula

def pos (i t : Nat) : Literal := ⟨3*i+t,true⟩
def neg (i t : Nat) : Literal := ⟨3*i+t,false⟩
def vertex (i : Nat) : Clause := #v[pos i 0,pos i 1,pos i 2]
def edge (i j t : Nat) : Clause := #v[neg i t,neg j t,neg j t]
def sat (y : List Bool) (n : Nat) : Formula := ⟨((List.range n).map vertex) ++
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if y.getD (i*n+j) false then (List.range 3).map (edge i j) else []⟩

theorem spec (y : List Bool) (n : Nat) : (sat y n).Satisfiable ↔
    ∃ c : Fin n → Fin 3, ∀ i j, y.getD (i.val*n+j.val) false = true → c i ≠ c j := by
  classical
  constructor
  · rintro ⟨a,ha⟩
    have hv (i : Fin n) : ∃ t : Fin 3, a (3*i.val+t.val) = true := by
      have h := ha (vertex i.val) (List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))
      simp [vertex,pos,Clause.eval,Literal.eval] at h
      rcases h with (h|h)|h
      · exact ⟨0,by simpa using h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    refine ⟨fun i => (hv i).choose, ?_⟩
    intro i j hij eq
    let t := (hv i).choose
    have he := ha (edge i.val j.val t.val) (by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr; refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
      apply List.mem_flatMap.mpr; refine ⟨j.val,List.mem_range.mpr j.isLt,?_⟩
      rw [if_pos hij]; exact List.mem_map.mpr ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩)
    have hi : a (3*i.val+t.val) = true := (hv i).choose_spec
    have hj : a (3*j.val+t.val) = true := by simpa only [t,eq] using (hv j).choose_spec
    simp [edge,neg,Clause.eval,Literal.eval,hi,hj] at he
  · rintro ⟨c,hc⟩
    let a (x : Nat) := if h : x/3 < n then decide ((c ⟨x/3,h⟩).val = x%3) else false
    have ev (i : Fin n) (t : Fin 3) : a (3*i.val+t.val) = decide (c i = t) := by
      have h : (3*i.val+t.val)/3 = i.val := by omega
      have h' : (3*i.val+t.val)%3 = t.val := by omega
      simp [a,h,h',i.isLt,Fin.ext_iff]
    refine ⟨a,?_⟩
    intro cl hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
      let v : Fin n := ⟨i,List.mem_range.mp hi⟩
      have hh := ev v (c v)
      generalize h : c v = t at hh
      fin_cases t <;> simp_all [vertex,Clause.eval,pos,Literal.eval,v]
    · obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hm
      split at hm
      case isFalse => contradiction
      rename_i h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      let u : Fin n := ⟨i,List.mem_range.mp hi⟩
      let v : Fin n := ⟨j,List.mem_range.mp hj⟩
      let z : Fin 3 := ⟨t,List.mem_range.mp ht⟩
      have hn := hc u v h
      have hu := ev u z
      have hv := ev v z
      change a (3*i+t) = _ at hu
      change a (3*j+t) = _ at hv
      by_cases e : c u = z <;> simp_all [edge,Clause.eval,neg,Literal.eval]
      exact Ne.symm hn

def impossible : Formula := ⟨[#v[pos 0 0,pos 0 0,pos 0 0], #v[neg 0 0,neg 0 0,neg 0 0]]⟩
theorem impossible_no : ¬ impossible.Satisfiable := by
  rintro ⟨a,h⟩
  have h1 := h _ (List.Mem.head _)
  have h2 := h _ (List.Mem.tail _ (List.Mem.head _))
  simp_all [pos,neg,Literal.eval,Clause.eval]

def fromBits (y : List Bool) : Formula :=
  if y.length = y.length.sqrt*y.length.sqrt then sat y y.length.sqrt else impossible

theorem exact_graph (y : List Bool) : (fromBits y).Satisfiable ↔
    ∃ (n : Nat) (c : Fin n → Fin 3), y.length = n*n ∧
      ∀ i j, y.getD (i.val*n+j.val) false = true → c i ≠ c j := by
  unfold fromBits
  split <;> rename_i h
  · rw [spec]; constructor
    · rintro ⟨c,hc⟩; exact ⟨_,c,h,hc⟩
    · rintro ⟨n,c,hn,hc⟩
      have e : y.length.sqrt = n := by rw [hn]; simp
      rw [e]; exact ⟨c,hc⟩
  · constructor
    · exact fun hx => (impossible_no hx).elim
    · rintro ⟨n,c,hn,hc⟩
      exact (h (by rw [hn]; simp)).elim
end MatrixSAT
end

-- Framed2
section
/- Framed identifiers for the OpenAI 3344da59 binary SAT decoder. -/
namespace MatrixFramed
open Compact.WS UGBridge.SAT OAI.UniqueGamesTheorem.BinaryFormula OAI.UniqueGamesTheorem.BinaryEncoding
abbrev rep (n : Nat) := List.replicate n true
def name (n : Nat) := bitsValue (rep n)
theorem step (n : Nat) : name (n+1) = 2*name n+1 := by simp [name,rep,List.replicate_succ,bitsValue,Nat.bit]
theorem inj : Function.Injective name := (strictMono_nat_of_lt_succ (fun n => by rw [step]; omega)).injective
theorem canonical (n : Nat) : (name n).bits = rep n := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change (Nat.bit true (name n)).bits = _
   rw [Nat.bits_append_bit _ _ (by simp), ih]; rfl

theorem framed (n : Nat) : UGBridge.SAT.frame (rep n) = rep (2*n) ++ [false] := by
 induction n with
 | zero => rfl
 | succ n ih => rw [show 2*(n+1) = (2*n+1)+1 by omega]; unfold rep at *; rw [List.replicate_succ,UGBridge.SAT.frame,ih]; rfl

def words (prefixLen : Nat) (positive : Bool) (n : Nat) := if positive then [prefixLen+1+2*n] else [prefixLen,2*n]
def prog (k : Nat) (p : Bool) (n : E α) : W α := if p then .word (.bin .add (.const (k+1)) (.bin .mul (.const 2) n)) else .cat (.word (.const k)) (.word (.bin .mul (.const 2) n))
theorem emit (k p) (n : E α) (x v) : (prog k p n).eval x v = words k p (n.val x v) := by cases p <;> rfl
theorem wire (k p n) : ugWords (words k p n) = rep k ++ p :: UGBridge.SAT.frame (rep n) := by
 rw [framed]; cases p <;> simp [words,ugWords,OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWords,OAI.UniqueGamesTheorem.Foundations.Complexity.encodeWord,rep,List.replicate_add,List.append_assoc]
theorem parsed (p n rest) : OAI.UniqueGamesTheorem.BinaryEncoding.parseLiteral (ugWords (words 0 p n) ++ rest) = some (⟨name n,p⟩,rest) := by
 rw [wire]; simp [rep,OAI.UniqueGamesTheorem.BinaryEncoding.parseLiteral,OAI.UniqueGamesTheorem.BinaryEncoding.parseName,unframe, show (bitsValue (rep n)).bits = rep n from canonical n, name]
end MatrixFramed
end

-- MatrixWord2
section
namespace MatrixFramed
open Compact.WS MatrixSAT OAI.UniqueGamesTheorem.BinaryFormula UGBridge.SAT Turing
def rn (l : Literal) : Literal := ⟨name l.name,l.positive⟩
def rc (c : Clause) : Clause := c.map rn
def rf (f : Formula) : Formula := ⟨f.clauses.map rc⟩
theorem sat_iff (f : Formula) : (rf f).Satisfiable ↔ f.Satisfiable := by
 classical
 have ev (c : Clause) (a b : Nat → Bool) (h : ∀ n, a (name n) = b n) : (rc c).eval a = c.eval b := by simp [rc,rn,Clause.eval,Literal.eval,h]
 constructor
 · rintro ⟨a,ha⟩; exact ⟨a ∘ name, fun c hc => (ev c a _ (fun _ => rfl)).symm.trans (ha _ (List.mem_map.mpr ⟨c,hc,rfl⟩))⟩
 · rintro ⟨b,hb⟩; let a := b ∘ Function.invFun name
   refine ⟨a,?_⟩; intro c hc; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
   exact (ev d a b (fun n => congrArg b (Function.leftInverse_invFun inj n))).trans (hb d hd)
def cw (v : Clause) := words 1 (v[0]).positive (v[0]).name ++ words 0 (v[1]).positive (v[1]).name ++ words 0 (v[2]).positive (v[2]).name
theorem catWords (a b : List Nat) : ugWords (a++b) = ugWords a ++ ugWords b := by
 induction a with
 | nil => rfl
 | cons x xs ih => change _ ++ ugWords (xs ++ b) = (_ ++ ugWords xs) ++ _; rw [ih,List.append_assoc]
theorem cw_ok (c : Clause) : ugWords (cw c) = true :: clause (rc c) := by simp [cw,catWords,wire,clause,lit,rc,rn,canonical,rep]
def fw (f : Formula) := f.clauses.flatMap cw ++ [0]
theorem fw_ok (f : Formula) : ugWords (fw f) = body (rf f).clauses := by
 obtain ⟨cs⟩ := f; change ugWords (cs.flatMap cw ++ [0]) = body (cs.map rc)
 induction cs with
 | nil => rfl
 | cons c cs ih => simp [List.append_assoc,catWords,cw_ok,body,← ih]

def triple (p : Bool) (a b c : E α) : W α := .cat (prog 1 p a) (.cat (prog 0 p b) (prog 0 p c))
def ix (i t : E α) : E α := .bin .add (.bin .mul (.const 3) i) t
def vert (i : E α) := triple true (ix i (.const 0)) (ix i (.const 1)) (ix i (.const 2))
def ed (i j t : E α) := triple false (ix i t) (ix j t) (ix j t)
def good : W Empty := .cat (.range MatrixShape.dim (vert (.var none))) (.range MatrixShape.dim (.range MatrixShape.dim (.guard (.read (.bin .add (.bin .mul (.var (some none)) MatrixShape.dim) (.var none))) (.range (.const 3) (ed (.var (some (some none))) (.var (some none)) (.var none))) .nil)))
def fixed : List Nat → W α | [] => .nil | n::ns => .cat (.word (.const n)) (fixed ns)
theorem fixed_ok (ns : List Nat) (x : List Bool) (v : α → Nat) : (fixed ns).eval x v = ns := by induction ns <;> simp_all [fixed,W.eval,E.val]
def allP : W Empty := .cat (.guard MatrixShape.valid good (fixed (impossible.clauses.flatMap cw))) (.word (.const 0))
theorem good_ok (x : List Bool) : good.eval x Empty.elim = (sat x x.length.sqrt).clauses.flatMap cw := by
 simp [good,W.eval,MatrixShape.dim_ok,E.val,sat,List.flatMap_append,List.flatMap_map,List.flatMap_assoc,Function.comp_def]
 simp [vert,ed,triple,W.eval,emit,ix,E.val,Op.eval,vertex,edge,cw,neg,pos, List.getD_eq_getElem?_getD]
 congr 1; funext i; congr 1; funext j; split_ifs <;> simp [List.flatMap_map] <;> rfl

theorem all_ok (x : List Bool) : allP.eval x Empty.elim = fw (fromBits x) := by
 have flag : MatrixShape.valid.val x Empty.elim = if x.length = x.length.sqrt*x.length.sqrt then 1 else 0 := by simp [MatrixShape.valid,E.val,MatrixShape.dim_ok,Op.eval]
 change (if MatrixShape.valid.val x Empty.elim ≠ 0 then _ else _) ++ [0] = _ ++ [0]
 rw [flag]; unfold fromBits; split <;> rename_i h
 · rw [if_pos one_ne_zero, good_ok]
 · rw [if_neg (by simp), fixed_ok]
def output (x : List Bool) := body (rf (fromBits x)).clauses
noncomputable def machine : TM2ComputableInPolyTime id id output := ofW allP id id output (fun x => by rw [id_eq,all_ok,fw_ok];rfl)
theorem finite (k) : Finite (machine.tm.Γ k) := inferInstanceAs (Finite Bool)
theorem language_ok (x : List Bool) : OAI.UniqueGamesTheorem.BinaryLanguage.language (output x) ↔ ∃ (n : Nat) (c : Fin n → Fin 3), x.length = n*n ∧ ∀ i j, x.getD (i.val*n+j.val) false = true → c i ≠ c j := (language_body (rf (fromBits x))).trans ((sat_iff _).trans (exact_graph x))
end MatrixFramed
end

-- LeafMat
section
namespace LeafProofs
open OAI.UniqueGamesTheorem.BinaryFormula OAI.UniqueGamesTheorem.BinaryEncoding OAI.UniqueGamesTheorem.BinaryLanguage

def enc (cs : List (Fin 3 → ℕ × Bool)) : List Bool :=
  (cs.flatMap fun c => true :: (List.finRange 3).flatMap fun t =>
    (c t).2 :: ((c t).1.bits.flatMap fun b => [true, b]) ++ [false]) ++ [false]
def Sat (cs : List (Fin 3 → ℕ × Bool)) : Prop := ∃ a : ℕ → Bool, ∀ c ∈ cs, ∃ t, a (c t).1 = (c t).2
def SAT3 (x : List Bool) : Prop := ∃ cs, x = enc cs ∧ Sat cs

def toC (v : Clause) : Fin 3 → ℕ × Bool := fun t => (v[t].name, v[t].positive)
def ofC (c : Fin 3 → ℕ × Bool) : Clause := #v[⟨(c 0).1,(c 0).2⟩,⟨(c 1).1,(c 1).2⟩,⟨(c 2).1,(c 2).2⟩]
theorem ofC_toC (v : Clause) : ofC (toC v) = v := by ext i hi; interval_cases i <;> rfl

theorem frame_eq (bs : List Bool) : UGBridge.SAT.frame bs = (bs.flatMap fun b => [true, b]) ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [UGBridge.SAT.frame, ih]

theorem body_eq (cs : List Clause) : UGBridge.SAT.body cs = enc (cs.map toC) := by
  induction cs with
  | nil => rfl
  | cons v cs ih =>
    rw [UGBridge.SAT.body, ih]
    simp [enc, UGBridge.SAT.clause, UGBridge.SAT.lit, frame_eq, toC, List.finRange_succ, Fin.succ]

theorem lit_eval (l : Literal) (a : ℕ → Bool) : l.eval a = true ↔ a l.name = l.positive := by
  cases l with | mk n p => cases p <;> simp [Literal.eval]

theorem sat_iff (cs : List Clause) : Sat (cs.map toC) ↔ (Formula.mk cs).Satisfiable := by
  unfold Sat Formula.Satisfiable
  refine exists_congr fun a => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun v _ => ?_
  simp only [Clause.eval, Bool.or_eq_true, lit_eval, toC, Fin.exists_fin_succ]
  simp [or_assoc, Fin.succ, Fin.exists_fin_two]


theorem unframe' : ∀ (xs bs rest : List Bool), parseFrame xs = some (bs, rest) → xs = UGBridge.SAT.frame bs ++ rest
  | false :: r, bs, rest, h => by simp [parseFrame] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | true :: b :: r, bs, rest, h => by
    simp only [parseFrame] at h
    rcases hp : parseFrame r with _ | ⟨bs', rest'⟩ <;> simp [hp] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [UGBridge.SAT.frame, unframe' r bs' rest' hp]
  | [], _, _, h => by simp [parseFrame] at h
  | [true], _, _, h => by simp [parseFrame] at h

theorem unlit' (xs : List Bool) (l : Literal) (rest : List Bool) (h : parseLiteral xs = some (l, rest)) :
    xs = UGBridge.SAT.lit l ++ rest := by
  match xs, h with
  | s :: inp, h =>
    rcases hp : parseFrame inp with _ | ⟨ds, r⟩
    · simp [parseLiteral, parseName, hp] at h
    · have key : parseName inp = if ds = (bitsValue ds).bits then some (bitsValue ds, r) else none := by
        simp [parseName, hp]
      split at key
      · rename_i hd
        have h' : some ((⟨bitsValue ds, s⟩ : Literal), r) = some (l, rest) := by
          simpa [parseLiteral, key] using h
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rw [unframe' _ _ _ hp]
        show s :: (UGBridge.SAT.frame ds ++ r) = (s :: UGBridge.SAT.frame (bitsValue ds).bits) ++ r
        rw [← hd]; rfl
      · simp [parseLiteral, key] at h

theorem unclause' (xs : List Bool) (v : Clause) (rest : List Bool) (h : parseClause xs = some (v, rest)) :
    xs = UGBridge.SAT.clause v ++ rest := by
  simp only [parseClause] at h
  rcases h1 : parseLiteral xs with _ | ⟨a, r1⟩ <;> simp [h1] at h
  rcases h2 : parseLiteral r1 with _ | ⟨b, r2⟩ <;> simp [h2] at h
  rcases h3 : parseLiteral r2 with _ | ⟨c, r3⟩ <;> simp [h3] at h
  obtain ⟨hv, rfl⟩ := h
  have hv' : v = #v[a, b, c] := (Vector.toArray_inj.mp hv).symm
  subst hv'
  rw [unlit' _ _ _ h1, unlit' _ _ _ h2, unlit' _ _ _ h3]
  simp [UGBridge.SAT.clause, List.append_assoc]

theorem unclauses : ∀ (n : ℕ) (xs : List Bool) (cs : List Clause) (rest : List Bool),
    parseClauses n xs = some (cs, rest) → xs = UGBridge.SAT.body cs ++ rest
  | 0, _, _, _, h => by simp [parseClauses] at h
  | n+1, false :: r, cs, rest, h => by simp [parseClauses] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | n+1, [], _, _, h => by simp [parseClauses] at h
  | n+1, true :: r, cs, rest, h => by
    simp only [parseClauses] at h
    rcases h1 : parseClause r with _ | ⟨v, r1⟩ <;> simp [h1] at h
    rcases h2 : parseClauses n r1 with _ | ⟨cs', r2⟩ <;> simp [h2] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [unclause' _ _ _ h1, unclauses n _ _ _ h2]
    simp [UGBridge.SAT.body, List.append_assoc]

/-- Canonical encodings are exactly the accepted inputs of the OpenAI decoder. -/
theorem lang_iff (x : List Bool) : language x ↔ SAT3 x := by
  constructor
  · rintro ⟨⟨cs⟩, hf, hs⟩
    refine ⟨cs.map toC, ?_, (sat_iff cs).2 hs⟩
    rw [← body_eq]
    unfold decodeFormula at hf
    rcases hp : parseClauses (x.length + 1) x with _ | ⟨cs', rest⟩
    · rw [hp] at hf; simp at hf
    · rw [hp] at hf
      by_cases hr : rest = []
      · subst hr; simp at hf; subst hf
        simpa using unclauses _ _ _ _ hp
      · simp [hr] at hf
  · rintro ⟨cs, rfl, hs⟩
    have h : enc cs = UGBridge.SAT.body (cs.map ofC) := by
      rw [body_eq, List.map_map]; congr 1
      symm; apply List.map_id''; intro c; funext t; fin_cases t <;> rfl
    rw [h, UGBridge.SAT.language_body]
    rw [← sat_iff, List.map_map]
    have : (toC ∘ ofC) = id := by funext c t; fin_cases t <;> rfl
    rwa [this, List.map_id]

theorem H2_proof : OMA.R_wp_unique_games_conjecture_R1_H2_R1.H2 := by
  refine ⟨MatrixFramed.output, ⟨MatrixFramed.machine, MatrixFramed.finite⟩, fun y => ?_⟩
  exact (lang_iff _).symm.trans (MatrixFramed.language_ok y)

end LeafProofs
theorem preleg_ported_OMA_solution_1 : OMA.R_wp_unique_games_conjecture_R1_H2_R1.H2 := LeafProofs.H2_proof
end

-- ===== bridge from the OpenAI comparator challenge statement theorem11 to step R1.H2.R1.H1 =====
/-! Bridge: the binary-3SAT to gap-unique-games step of the merged chain (hypothesis H1 of reduction
wp-unique-games-conjecture.R1.H2.R1) from the statement of the OpenAI comparator challenge theorem11. -/
namespace UGBridge11

open OAI.UniqueGamesTheorem OAI.UniqueGamesTheorem.Foundations OAI.UniqueGamesTheorem.Foundations.Target

/-- The statement of `OAI.UniqueGamesTheorem.theorem11` (ComparatorChallenges/UniqueGamesTheorem.lean of
openai/math): binary 3SAT reduces in polynomial time to simple bipartite translation unique games. -/
def OAITheorem11 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
    Nonempty (OAI.UniqueGamesTheorem.Explicit.MachineOutputContract.BinaryGapReduction ε δ)

def permOf {q : ℕ} (T : PermutationTable q) : Equiv.Perm (Fin q) :=
  ⟨fun i => T.images[i], fun i => T.inverseImages[i], T.leftInverse, T.rightInverse⟩

def toEdge {n q : ℕ} (c : Constraint n q) : Fin n × Fin n × Equiv.Perm (Fin q) :=
  (c.source, c.target, permOf c.permutation)

theorem nodup_of_inj {α β : Type} (l : List α) (f : α → β)
    (h : Function.Injective (fun i : Fin l.length => f l[i])) : (l.map f).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hi := i.2; have hj := j.2
  simp only [List.length_map] at hi hj
  have := @h ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)
  ext; simpa using congrArg Fin.val this

def conv {q : ℕ} (G : Instance q)
    (hs : Explicit.MachineOutputContract.SimpleBipartite G) :
    OMA.S_wp_unique_games_conjecture.Instance q :=
  ⟨G.vertices, G.constraints.map toEdge, by simpa using G.nonempty, by
    rw [List.map_map]
    exact nodup_of_inj _ _ hs.endpoints_injective⟩

theorem encodeWords_eq (ws : List ℕ) :
    Complexity.encodeWords ws = ws.flatMap OMA.S_wp_unique_games_conjecture.unary := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [Complexity.encodeWords, ih]; rfl

theorem tableWords_eq {q : ℕ} (T : PermutationTable q) :
    Complexity.tableWords T = List.ofFn fun i : Fin q => ((permOf T) i).val := by
  apply List.ext_getElem
  · simp [Complexity.tableWords]
  · intro i h1 h2
    simp [Complexity.tableWords, permOf]

theorem bits_conv {q : ℕ} (G : Instance q)
    (hs : Explicit.MachineOutputContract.SimpleBipartite G) :
    (conv G hs).bits = Complexity.gameBits G := by
  unfold OMA.S_wp_unique_games_conjecture.Instance.bits Complexity.gameBits Complexity.gameWords
  rw [encodeWords_eq]
  simp only [conv, List.length_map, List.flatMap_map]
  congr 3
  funext c
  simp [Complexity.constraintWords, tableWords_eq, toEdge]

theorem count_eq {n q : ℕ} (a : Fin n → Fin q) (l : List (Constraint n q)) :
    ((l.map toEdge).filter fun e => decide (a e.2.1 = e.2.2 (a e.1))).length
      = countSatisfied a l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.filter_cons, countSatisfied, Constraint.satisfied]
    by_cases h : c.permutation.images[a c.source] = a c.target
    · have h' : a (toEdge c).2.1 = (toEdge c).2.2 (a (toEdge c).1) := h.symm
      simp [h, h', ih]; omega
    · have h' : ¬ a (toEdge c).2.1 = (toEdge c).2.2 (a (toEdge c).1) := fun e => h e.symm
      simp [h', ih]; exact h

theorem fraction_conv {q : ℕ} (G : Instance q)
    (hs : Explicit.MachineOutputContract.SimpleBipartite G) (a : Fin G.vertices → Fin q) :
    (conv G hs).fraction a = (countSatisfied a G.constraints : ℝ) / G.constraints.length := by
  unfold OMA.S_wp_unique_games_conjecture.Instance.fraction
    OMA.S_wp_unique_games_conjecture.Instance.satisfied
  simp only [conv, List.length_map]
  rw [count_eq]

theorem stepA_of_theorem11 (h : OAITheorem11) : OMA.R_wp_unique_games_conjecture_R1_H2_R1.H1 := by
  refine ⟨1/2, by norm_num, fun ε δ hε hε' hδ hδ' => ?_⟩
  obtain ⟨R⟩ := h δ ε hδ hδ' hε hε'
  refine ⟨R.alphabet, fun x => conv (R.construct x) (R.simpleBipartite x), ?_, fun x => ⟨?_, ?_⟩⟩
  · exact ⟨⟨R.computation.toTM2ComputableAux, R.computation.time, fun x => by
      rw [bits_conv]; exact R.computation.outputsFun x⟩, R.finiteAlphabet⟩
  · intro hx
    obtain ⟨a, ha⟩ := R.completeness x ((LeafProofs.lang_iff x).2 hx)
    exact ⟨a, by rw [fraction_conv]; exact ha⟩
  · intro hx a
    exact (fraction_conv (R.construct x) (R.simpleBipartite x) a).trans_le
      (R.soundness x (fun hl => hx ((LeafProofs.lang_iff x).1 hl)) a)

end UGBridge11

-- ===== the single open statement, the assembly, and the alternative route through the upstream leaves =====
namespace UGLeaves

/-- OPEN (the only gap of this file): the statement of `OAI.UniqueGamesTheorem.theorem11`, the comparator
challenge of OpenAI, The Unique Games Theorem (openai/math, lean/ComparatorChallenges/UniqueGamesTheorem.lean):
for all `ε, δ` in `(0, 1/2)`, binary 3SAT reduces in polynomial time to simple bipartite translation unique
games with completeness `1 - ε` and soundness `δ`. Its proof there is the import closure of
lean/OAI/Computability/UniqueGames/Main.lean. -/
theorem oai_theorem11 : UGBridge11.OAITheorem11 := by
  sorry

/-- Binary 3SAT to gap unique games (step R1.H2.R1.H1), from theorem11. -/
theorem step_A : OMA.R_wp_unique_games_conjecture_R1_H2_R1.H1 :=
  UGBridge11.stepA_of_theorem11 oai_theorem11

/-- 3-Coloring to gap unique games (step R1.H2). -/
theorem step_R1_H2 : OMA.R_wp_unique_games_conjecture_R1.H2 :=
  OMA.R_wp_unique_games_conjecture_R1_H2_R1.main step_A preleg_ported_OMA_solution_1

/-- NP-hardness of 3-Coloring (Cook-Levin and Karp, step R1.H1), merged upstream. -/
theorem step_R1_H1 : OMA.R_wp_unique_games_conjecture_R1.H1 :=
  OMAProof.Leaf_R1_H1.leaf_main

/-- Conditional form of step R1.H2: the statement of theorem11 implies that 3-Coloring reduces to gap unique
games. No open statement is used. -/
theorem step_R1_H2_of_theorem11 (h : UGBridge11.OAITheorem11) : OMA.R_wp_unique_games_conjecture_R1.H2 :=
  OMA.R_wp_unique_games_conjecture_R1_H2_R1.main (UGBridge11.stepA_of_theorem11 h) preleg_ported_OMA_solution_1

/-- Conditional form of the whole result: the statement of the OpenAI comparator challenge theorem11 implies
the site statement of the unique games conjecture. No open statement is used. -/
theorem main_of_theorem11 (h : UGBridge11.OAITheorem11) : type_of% @OMA.S_wp_unique_games_conjecture.main :=
  OMA.R_wp_unique_games_conjecture_R1.main step_R1_H1 (step_R1_H2_of_theorem11 h)

/-- PROVED: the raw Dinur-Steurer parallel repetition bound for projection games (hypothesis H1 of the
split of the amplification step in open PR 131219), from the ported OpenAI theorem `final_repetition_value`. -/
theorem leaf_DS : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMAProof.DS.UGBridgeDS.ds_H1

/-- Upstream leaf R1.H2.R1.H1.R1.H2.R1.H2 (amplification), from the constructive amplification alone. -/
theorem leaf_L2b_of_amp (hamp : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2) :
    OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.main leaf_DS hamp

/-- Alternative route to step R1.H2.R1.H1 through the three open upstream leaves: the parity-table leaf
R1.H2.R1.H1.R1.H1, the matrix-gap leaf R1.H2.R1.H1.R1.H2.R1.H1 and the constructive amplification. -/
theorem step_A_of_leaves (hL1 : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1.H1)
    (hL2a : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.H1)
    (hamp : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2) :
    OMA.R_wp_unique_games_conjecture_R1_H2_R1.H1 :=
  OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1.main hL1
    (OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1.main hL2a (leaf_L2b_of_amp hamp))

end UGLeaves

theorem OMA.solution : type_of% @OMA.S_wp_unique_games_conjecture.main := by
  exact OMA.R_wp_unique_games_conjecture_R1.main UGLeaves.step_R1_H1 UGLeaves.step_R1_H2
