import FormalConjectures.ErdosProblems.«1038»

/-
CREDIT (value and definitions; no proof code copied yet):
The value OMA.answer below is the infimum claimed by Shouqiao Wang (informal proof by
Shouqiao Wang and GPT-5.6 Sol, building on Terence Tao's upper bound and reductions),
proof claim 8 at https://www.erdosproblems.com/forum/thread/1038/proof-claims#proof-claim-8
Original Lean formalization (MIT license, Copyright (c) 2026 Shouqiao Wang):
https://github.com/ShouqiaoW/erdos/tree/dc20752268ede5a3548e3d63ae74e45c3cfcf78c/1038/lean
Port to Lean 4.33.0 / mathlib 4.33.0 in plby/lean-proofs:
https://github.com/plby/lean-proofs  src/latest/ErdosProblems/Erdos1038/Definitions.lean
(the definitions qCeiling, H, s, A, IsSoftRoot, qSoft, exteriorEquation, uMinus, uPlus,
Lambda, IsLambdaMinimizer, qStar, L are taken from that file, renamed with the OMA prefix).

The value: L = Lambda qStar, where Lambda is the one-cut length function and qStar its
minimizer on (0, qSoft]. The source proves 1.834430475762661 < L < 1.834430475762662.
The sInf in the helper definitions only selects roots of explicit transcendental
equations (unique by the source); it is never an infimum of the sublevel measure.
-/

open scoped ENNReal
open MeasureTheory

/-- Right endpoint of the q-domain of the one-cut parametrization. -/
noncomputable def OMA.qCeiling : ℝ := 3 - 2 * Real.sqrt 2

/-- H(q) = 2q/(1+q)^2. -/
noncomputable def OMA.H (q : ℝ) : ℝ := 2 * q / (1 + q) ^ 2

/-- s(q) = (1-q)/(1+q). -/
noncomputable def OMA.s (q : ℝ) : ℝ := (1 - q) / (1 + q)

/-- Endpoint-atom mass in the one-cut parametrization. -/
noncomputable def OMA.A (q : ℝ) : ℝ := Real.log (OMA.H q) / Real.log q

/-- Characterizing predicate of the soft-edge parameter. -/
def OMA.IsSoftRoot (q : ℝ) : Prop :=
  q ∈ Set.Ioo 0 OMA.qCeiling ∧ OMA.A q = OMA.s q

/-- The soft-edge parameter (the unique soft root, about 0.123630684649383). -/
noncomputable def OMA.qSoft : ℝ := sInf {q : ℝ | OMA.IsSoftRoot q}

/-- Exterior crossing equation of the one-cut potential. -/
def OMA.exteriorEquation (q u : ℝ) : Prop :=
  OMA.A q * Real.log ((u - q) / |1 - q * u|) = Real.log u

/-- The exterior root in the range u > 1/q. -/
noncomputable def OMA.uMinus (q : ℝ) : ℝ :=
  sInf {u : ℝ | q⁻¹ < u ∧ OMA.exteriorEquation q u}

/-- The nontrivial root in 1 < u < 1/q, set to 1 at q = qSoft. -/
noncomputable def OMA.uPlus (q : ℝ) : ℝ :=
  if q = OMA.qSoft then 1 else
    sInf {u : ℝ | 1 < u ∧ u < q⁻¹ ∧ OMA.exteriorEquation q u}

/-- The one-cut length function. -/
noncomputable def OMA.Lambda (q : ℝ) : ℝ :=
  OMA.H q * (OMA.uMinus q + (OMA.uMinus q)⁻¹ - OMA.uPlus q - (OMA.uPlus q)⁻¹)

/-- A global minimizer of Lambda on (0, qSoft]. -/
def OMA.IsLambdaMinimizer (q : ℝ) : Prop :=
  q ∈ Set.Ioc 0 OMA.qSoft ∧ ∀ r ∈ Set.Ioc 0 OMA.qSoft, OMA.Lambda q ≤ OMA.Lambda r

/-- The minimizer of Lambda (about 0.025715536866527). -/
noncomputable def OMA.qStar : ℝ := sInf {q : ℝ | OMA.IsLambdaMinimizer q}

/-- The claimed value of the infimum (about 1.8344304757626615). -/
noncomputable def OMA.L : ℝ := OMA.Lambda OMA.qStar

noncomputable def OMA.answer : ℝ≥0∞ := ENNReal.ofReal OMA.L

/-- Glue (fully proved): the value follows from a lower bound for every admissible
polynomial plus admissible polynomials whose sublevel measure comes within any eps of L.
Ready to serve as the main step of a two-hypothesis reduction. -/
theorem OMA.core_of_bounds
    (hlb : ∀ f : Polynomial ℝ, f.Monic → f ≠ 1 →
      (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree →
      ENNReal.ofReal OMA.L ≤ volume {x | |f.eval x| < 1})
    (hub : ∀ ε : ℝ, 0 < ε → ∃ f : Polynomial ℝ, f.Monic ∧ f ≠ 1 ∧
      (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree ∧
      volume {x | |f.eval x| < 1} ≤ ENNReal.ofReal (OMA.L + ε)) :
    ENNReal.ofReal OMA.L =
      ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
        (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
        volume {x | |f.1.eval x| < 1} := by
  apply le_antisymm
  · exact le_iInf fun f => hlb f.1 f.2.1 f.2.2.1 f.2.2.2
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hub (ε : ℝ) (NNReal.coe_pos.mpr hε)
    refine le_trans (iInf_le _ ⟨f, hf1, hf2, hf3⟩) ?_
    refine le_trans hf4 ?_
    refine le_trans ENNReal.ofReal_add_le ?_
    exact le_of_eq (by rw [ENNReal.ofReal_coe_nnreal])

/-- The whole open content: the infimum of the sublevel measure equals L.
This is the first conjunct of the main theorem of the credited formalization
(3194 modules, about 229500 lines); it is NOT proved here. -/
theorem OMA.core :
    ENNReal.ofReal OMA.L =
      ⨅ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
        (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
        volume {x | |f.1.eval x| < 1} := by
  sorry

theorem OMA.solution : Erdos1038.erdos_1038.parts.i.answer = OMA.answer → type_of% @Erdos1038.erdos_1038.parts.i := by
  intro h
  rw [h]
  exact OMA.core
