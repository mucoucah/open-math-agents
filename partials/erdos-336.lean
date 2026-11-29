import OMAStatements.S_erdos_336

-- Problem: Erdős Problem 336
-- Upstream: formal-conjectures statements/erdos-336.lean:0 (declaration OMA.S_erdos_336.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- CREDIT: everything in namespace Erdos336 below (the sections marked MODULE) is copied, with comments and the
-- blanket option lines removed, from plby/lean-proofs (Apache-2.0 license), directory
-- src/latest/ErdosProblems/Erdos336/ (one section per source file, named in the MODULE line),
-- https://github.com/plby/lean-proofs/blob/HEAD/src/latest/ErdosProblems/Erdos336.lean
-- (Colin Snyder and GPT-5.6, F-160 proof claim for Erdos Problem 336, ported to Lean 4.33.0 in plby/lean-proofs).
--
-- STATUS (partial): one open lemma, Erdos336.eventualCyclicRemovalUpperThird (the finite cyclic removal bound
-- with constant 1/3, proved in the remaining modules of that port). Compiled here: the 54 source modules up to
-- EventualConditionalFinal (existence of the extremal function, the lower bound 1/3, and the reduction of the
-- limit to the cyclic removal bound), and the bridge OMA.E336Bridge from the plby statement (lists, least exact
-- order, attained maxima for r >= 2) to the catalogue statement (multisets, sInf, sSup).

-- MODULE ThickAbsorption
section
namespace Erdos336
def ZRepExactly (D : Set ℤ) (k : ℕ) (n : ℤ) : Prop :=
  ∃ xs : List ℤ,
    xs.length = k ∧
    (∀ x ∈ xs, x ∈ D) ∧
    xs.sum = n
def EventuallyExactlyZ (D : Set ℤ) (k : ℕ) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ZRepExactly D k n
def ExactPowerThick (D : Set ℤ) (k : ℕ) : Prop :=
  ∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, ZRepExactly D k (a + x)
def EventuallyWithOneExtra (D : Set ℤ) (c : ℤ) (h : ℕ) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
    ∃ j : ℕ, j ≤ h ∧ ZRepExactly D (h - j) (n - (j : ℤ) * c)
theorem eventuallyExactlyZ_of_thick_of_oneExtra
    {D : Set ℤ} {c : ℤ} {h k : ℕ}
    (hzero : 0 ∈ D)
    (hthick : ExactPowerThick D k)
    (hparent : EventuallyWithOneExtra D c h) :
    EventuallyExactlyZ D (k + h) := by
  let F : Finset ℤ := (Finset.range (h + 1)).image (fun j : ℕ => (j : ℤ) * c)
  obtain ⟨a, ha⟩ := hthick F
  obtain ⟨N, hN⟩ := hparent
  refine ⟨N + a, ?_⟩
  intro n hn
  have hbase : N ≤ n - a := by omega
  obtain ⟨j, hjh, ds, hdslen, hdsmem, hdssum⟩ := hN (n - a) hbase
  have hjmem : (j : ℤ) * c ∈ F := by
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjh), rfl⟩
  obtain ⟨ys, hyslen, hysmem, hyssum⟩ := ha ((j : ℤ) * c) hjmem
  refine ⟨ys ++ ds ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hyslen, hdslen, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with (hx | hx) | ⟨_, rfl⟩
    · exact hysmem x hx
    · exact hdsmem x hx
    · exact hzero
  · simp only [List.sum_append, List.sum_replicate,
      hyssum, hdssum]
    ring
end Erdos336
end

-- MODULE ParentSyndetic
section
namespace Erdos336
def ExactPowerEventuallySyndetic (D : Set ℤ) (c : ℤ) (h : ℕ) : Prop :=
  ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
    ∃ j : ℕ, j ≤ h ∧ ZRepExactly D h (n - (j : ℤ) * c)
theorem exactPowerEventuallySyndetic_of_oneExtra
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hzero : 0 ∈ D) (hparent : EventuallyWithOneExtra D c h) :
    ExactPowerEventuallySyndetic D c h := by
  obtain ⟨N, hN⟩ := hparent
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨j, hjh, xs, hxslen, hxsmem, hxssum⟩ := hN n hn
  refine ⟨j, hjh, xs ++ List.replicate j 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hxslen, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact hxsmem x hx
    · exact hzero
  · simp only [List.sum_append, hxssum, List.sum_replicate, nsmul_zero,
      add_zero]
end Erdos336
end

-- MODULE FiniteReflectionPigeonhole
section
namespace Erdos336
theorem exists_large_reflected_piece
    {S : Set ℤ} {X F : Finset ℤ} {u : ℤ}
    (hFne : F.Nonempty)
    (hXS : ∀ x ∈ X, x ∈ S)
    (hcover : ∀ x ∈ X, ∃ f ∈ F, u - x - f ∈ S) :
    ∃ f ∈ F, ∃ C : Finset ℤ,
      (∀ x ∈ C, x ∈ X ∧ x ∈ S ∧ (u - f) - x ∈ S) ∧
      X.card / F.card ≤ C.card := by
  classical
  let fdefault : ℤ := hFne.choose
  have hfdefault : fdefault ∈ F := hFne.choose_spec
  let pick : ℤ → ℤ := fun x =>
    if hx : x ∈ X then Classical.choose (hcover x hx) else fdefault
  have hpick_mem : ∀ x ∈ X, pick x ∈ F := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hcover x hx)).1
  have hpick_reflect : ∀ x ∈ X, u - x - pick x ∈ S := by
    intro x hx
    simp only [pick, dif_pos hx]
    exact (Classical.choose_spec (hcover x hx)).2
  have hmul : F.card * (X.card / F.card) ≤ X.card :=
    Nat.mul_div_le X.card F.card
  obtain ⟨f, hfF, hfcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      hpick_mem hFne hmul
  let C : Finset ℤ := {x ∈ X | pick x = f}
  refine ⟨f, hfF, C, ?_, ?_⟩
  · intro x hxC
    have hx : x ∈ X := (Finset.mem_filter.mp hxC).1
    have hpick : pick x = f := (Finset.mem_filter.mp hxC).2
    refine ⟨hx, hXS x hx, ?_⟩
    have href := hpick_reflect x hx
    rw [hpick] at href
    convert href using 1; ring
  · simpa [C] using hfcard
end Erdos336
end

-- MODULE SyndeticDenseReflection
section
namespace Erdos336
theorem exists_large_shift_piece
    {S : Set ℤ} {J F : Finset ℤ}
    (hFne : F.Nonempty)
    (hcover : ∀ n ∈ J, ∃ f ∈ F, n - f ∈ S) :
    ∃ f ∈ F, ∃ C : Finset ℤ,
      (∀ x ∈ C, x ∈ S ∧ x + f ∈ J) ∧
      J.card / F.card ≤ C.card := by
  classical
  let fdefault : ℤ := hFne.choose
  have hfdefault : fdefault ∈ F := hFne.choose_spec
  let pick : ℤ → ℤ := fun n =>
    if hn : n ∈ J then Classical.choose (hcover n hn) else fdefault
  have hpick_mem : ∀ n ∈ J, pick n ∈ F := by
    intro n hn
    simp only [pick, dif_pos hn]
    exact (Classical.choose_spec (hcover n hn)).1
  have hpick_S : ∀ n ∈ J, n - pick n ∈ S := by
    intro n hn
    simp only [pick, dif_pos hn]
    exact (Classical.choose_spec (hcover n hn)).2
  have hmul : F.card * (J.card / F.card) ≤ J.card :=
    Nat.mul_div_le J.card F.card
  obtain ⟨f, hfF, hfcard⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      hpick_mem hFne hmul
  let X : Finset ℤ := {n ∈ J | pick n = f}
  let C : Finset ℤ := X.image fun n => n - f
  refine ⟨f, hfF, C, ?_, ?_⟩
  · intro x hxC
    obtain ⟨n, hnX, rfl⟩ := Finset.mem_image.mp hxC
    have hnJ : n ∈ J := (Finset.mem_filter.mp hnX).1
    have hpick : pick n = f := (Finset.mem_filter.mp hnX).2
    constructor
    · simpa [hpick] using hpick_S n hnJ
    · simpa using hnJ
  · have hcardC : C.card = X.card := by
      apply Finset.card_image_iff.mpr
      intro a ha b hb hab
      exact sub_left_injective hab
    rw [hcardC]
    simpa [X] using hfcard
theorem exists_large_doubly_reflected_piece
    {S : Set ℤ} {J F : Finset ℤ} {u : ℤ}
    (hFne : F.Nonempty)
    (hcoverJ : ∀ n ∈ J, ∃ f ∈ F, n - f ∈ S)
    (hcoverReflect : ∀ x ∈ S, (∃ f ∈ F, u - x - f ∈ S)) :
    ∃ f₀ ∈ F, ∃ f₁ ∈ F, ∃ C : Finset ℤ,
      (∀ x ∈ C, x ∈ S ∧ x + f₀ ∈ J ∧ (u - f₁) - x ∈ S) ∧
      (J.card / F.card) / F.card ≤ C.card := by
  obtain ⟨f₀, hf₀, X, hX, hcardX⟩ :=
    exists_large_shift_piece hFne hcoverJ
  have hXS : ∀ x ∈ X, x ∈ S := fun x hx => (hX x hx).1
  have href : ∀ x ∈ X, ∃ f ∈ F, u - x - f ∈ S := by
    intro x hx
    exact hcoverReflect x (hXS x hx)
  obtain ⟨f₁, hf₁, C, hC, hcardC⟩ :=
    exists_large_reflected_piece hFne hXS href
  refine ⟨f₀, hf₀, f₁, hf₁, C, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxS, hxrefl⟩ := hC x hx
    exact ⟨hxS, (hX x hxX).2, hxrefl⟩
  · exact le_trans (Nat.div_le_div_right hcardX) hcardC
end Erdos336
end

-- MODULE FiniteFourier
section
namespace Erdos336
open scoped BigOperators ComplexConjugate
open Finset
noncomputable def cyclicFinsetFourier {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (k : ZMod N) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (-(a * k))
@[simp] lemma cyclicFinsetFourier_zero {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    cyclicFinsetFourier A 0 = A.card := by
  simp [cyclicFinsetFourier]
lemma cyclic_character_orthogonality {N : ℕ} [NeZero N] (x : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (x * k)) =
      if x = 0 then (N : ℂ) else 0 := by
  simpa [mul_comm] using
    AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar N)
theorem sum_fourier_mul_conj {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    (∑ k : ZMod N,
      cyclicFinsetFourier A k * conj (cyclicFinsetFourier A k)) =
      (N : ℂ) * A.card := by
  classical
  simp only [cyclicFinsetFourier, map_sum, Finset.sum_mul_sum]
  have hconj (y : ZMod N) :
      conj (ZMod.stdAddChar (-y)) = ZMod.stdAddChar y := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  simp_rw [hconj]
  simp_rw [← AddChar.map_add_eq_mul]
  have harg (i j k : ZMod N) : -(i * k) + j * k = (j - i) * k := by ring
  simp_rw [harg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ A, (N : ℂ) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [cyclic_character_orthogonality]
      rw [Finset.sum_eq_single y]
      · simp
      · intro b hb hby
        simp only [if_neg (sub_ne_zero.mpr hby)]
      · exact fun h => (h hy).elim
    _ = (N : ℂ) * A.card := by
      rw [Finset.sum_const]
      simp [mul_comm]
theorem sum_norm_sq_cyclicFinsetFourier {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) :
    (∑ k : ZMod N, ‖cyclicFinsetFourier A k‖ ^ 2) =
      (N : ℝ) * A.card := by
  have hc := sum_fourier_mul_conj A
  have h := congrArg Complex.re hc
  have hre (z : ℂ) : (z * conj z).re = Complex.normSq z := by
    rw [Complex.mul_conj]
    simp
  rw [Complex.re_sum] at h
  simp_rw [hre] at h
  simpa [Complex.normSq_eq_norm_sq] using h
noncomputable def cyclicLargeSpectrum {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (τ : ℝ) : Finset (ZMod N) :=
  Finset.univ.filter fun k => τ ≤ ‖cyclicFinsetFourier A k‖
theorem card_cyclicLargeSpectrum_mul_sq_le {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((cyclicLargeSpectrum A τ).card : ℝ) * τ ^ 2 ≤
      (N : ℝ) * A.card := by
  classical
  let Γ := cyclicLargeSpectrum A τ
  have hpoint : ∀ k ∈ Γ, τ ^ 2 ≤ ‖cyclicFinsetFourier A k‖ ^ 2 := by
    intro k hk
    have hk' : τ ≤ ‖cyclicFinsetFourier A k‖ := by
      simpa [Γ, cyclicLargeSpectrum] using hk
    nlinarith [norm_nonneg (cyclicFinsetFourier A k)]
  have hlower := Finset.card_nsmul_le_sum Γ
    (fun k => ‖cyclicFinsetFourier A k‖ ^ 2) (τ ^ 2) hpoint
  have hupper :
      (∑ k ∈ Γ, ‖cyclicFinsetFourier A k‖ ^ 2) ≤
        ∑ k : ZMod N, ‖cyclicFinsetFourier A k‖ ^ 2 := by
    exact Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _
  rw [sum_norm_sq_cyclicFinsetFourier A] at hupper
  simpa [nsmul_eq_mul] using le_trans hlower hupper
end Erdos336
end

-- MODULE FiniteBogolyubov
section
namespace Erdos336
open scoped BigOperators ComplexConjugate
open Finset
def ZModInFourfoldDifference {N : ℕ} (A : Finset (ZMod N)) (x : ZMod N) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x = a + b - c - d
theorem fourth_fourier_identity {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (x : ZMod N) :
    (∑ k : ZMod N,
      cyclicFinsetFourier A k ^ 2 * conj (cyclicFinsetFourier A k) ^ 2 *
        ZMod.stdAddChar (x * k)) =
    ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ A, ∑ d ∈ A,
      if x = a + b - c - d then (N : ℂ) else 0 := by
  classical
  simp only [cyclicFinsetFourier, pow_two, map_sum, Finset.sum_mul_sum]
  have hconj (y : ZMod N) :
      conj (ZMod.stdAddChar (-y)) = ZMod.stdAddChar y := by
    rw [AddChar.map_neg_eq_conj, Complex.conj_conj]
  simp_rw [hconj]
  have hprod (a b c d k : ZMod N) :
      ZMod.stdAddChar (-(a * k)) * ZMod.stdAddChar (-(b * k)) *
          (ZMod.stdAddChar (c * k) * ZMod.stdAddChar (d * k)) *
          ZMod.stdAddChar (x * k) =
        ZMod.stdAddChar ((x - a - b + c + d) * k) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [Finset.sum_mul]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [cyclic_character_orthogonality]
  congr 1
  apply propext
  constructor <;> intro h
  · linear_combination h
  · linear_combination h
lemma fourth_fourier_sum_eq_zero_of_not_mem {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (x : ZMod N)
    (hx : ¬ ZModInFourfoldDifference A x) :
    (∑ k : ZMod N,
      cyclicFinsetFourier A k ^ 2 * conj (cyclicFinsetFourier A k) ^ 2 *
        ZMod.stdAddChar (x * k)) = 0 := by
  rw [fourth_fourier_identity A x]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro c hc
  apply Finset.sum_eq_zero
  intro b hb
  apply Finset.sum_eq_zero
  intro d hd
  simp only [ite_eq_right_iff]
  intro hEq
  exfalso
  apply hx
  exact ⟨a, ha, b, hb, c, hc, d, hd, hEq⟩
lemma pow_two_mul_conj_pow_two (z : ℂ) :
    z ^ 2 * conj z ^ 2 = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
  calc
    z ^ 2 * conj z ^ 2 = (z * conj z) ^ 2 := by ring
    _ = (((‖z‖ : ℂ) ^ 2)) ^ 2 := by rw [Complex.mul_conj']
    _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
      push_cast
      ring
lemma stdAddChar_re_ge_half_of_close {N : ℕ} [NeZero N]
    {y : ZMod N}
    (hy : ‖ZMod.stdAddChar y - 1‖ ≤ (1 / 2 : ℝ)) :
    (1 / 2 : ℝ) ≤ (ZMod.stdAddChar y).re := by
  have hre := Complex.abs_re_le_norm (ZMod.stdAddChar y - 1)
  have habs : |(ZMod.stdAddChar y - 1).re| ≤ (1 / 2 : ℝ) :=
    le_trans hre hy
  have hneg := neg_abs_le ((ZMod.stdAddChar y - 1).re)
  norm_num [Complex.sub_re] at habs hneg ⊢
  linarith
lemma stdAddChar_re_ge_neg_one {N : ℕ} [NeZero N] (y : ZMod N) :
    (-1 : ℝ) ≤ (ZMod.stdAddChar y).re := by
  have hre := Complex.abs_re_le_norm (ZMod.stdAddChar y)
  have hnorm : ‖ZMod.stdAddChar y‖ = (1 : ℝ) := by simp
  rw [hnorm] at hre
  exact le_trans (neg_le_neg hre) (neg_abs_le _)
theorem mem_fourfoldDifference_of_largeSpectrum_close
    {N : ℕ} [NeZero N] (A : Finset (ZMod N)) (x : ZMod N)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτA : τ ≤ A.card)
    (hsmall :
      2 * ((N : ℝ) * A.card * τ ^ 2) < (A.card : ℝ) ^ 4)
    (hclose : ∀ k ∈ cyclicLargeSpectrum A τ,
      ‖ZMod.stdAddChar (x * k) - 1‖ ≤ (1 / 2 : ℝ)) :
    ZModInFourfoldDifference A x := by
  classical
  let F : ZMod N → ℂ := cyclicFinsetFourier A
  let w : ZMod N → ℝ := fun k => ‖F k‖ ^ 4
  let Γ : Finset (ZMod N) := cyclicLargeSpectrum A τ
  let Δ : Finset (ZMod N) :=
    Finset.univ.filter fun k => ¬ τ ≤ ‖F k‖
  have h0Γ : (0 : ZMod N) ∈ Γ := by
    simp only [Γ, cyclicLargeSpectrum, Finset.mem_filter, Finset.mem_univ,
      true_and]
    simpa [F] using hτA
  have hw0 : w (0 : ZMod N) = (A.card : ℝ) ^ 4 := by
    simp [w, F]
  have hw_nonneg (k : ZMod N) : 0 ≤ w k := by
    exact pow_nonneg (norm_nonneg _) _
  have hlarge_point : ∀ k ∈ Γ,
      (1 / 2 : ℝ) * w k ≤
        w k * (ZMod.stdAddChar (x * k)).re := by
    intro k hk
    have hre := stdAddChar_re_ge_half_of_close (hclose k hk)
    nlinarith [hw_nonneg k]
  have hlarge :
      (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 ≤
        ∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re := by
    have hsum := Finset.sum_le_sum hlarge_point
    have hsingle : w 0 ≤ ∑ k ∈ Γ, w k := by
      exact Finset.single_le_sum (fun k _ => hw_nonneg k) h0Γ
    rw [hw0] at hsingle
    calc
      (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 ≤
          (1 / 2 : ℝ) * ∑ k ∈ Γ, w k := by nlinarith
      _ = ∑ k ∈ Γ, (1 / 2 : ℝ) * w k := by
        rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re := hsum
  have hsmall_point : ∀ k ∈ Δ,
      w k ≤ τ ^ 2 * ‖F k‖ ^ 2 := by
    intro k hk
    have hk' : ‖F k‖ < τ := by
      have := (Finset.mem_filter.mp hk).2
      exact lt_of_not_ge this
    have hn := norm_nonneg (F k)
    have hsquare : ‖F k‖ ^ 2 ≤ τ ^ 2 :=
      (sq_le_sq₀ hn hτ).2 (le_of_lt hk')
    dsimp [w]
    calc
      ‖F k‖ ^ 4 = ‖F k‖ ^ 2 * ‖F k‖ ^ 2 := by ring
      _ ≤ τ ^ 2 * ‖F k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
  have hsmall_sum :
      (∑ k ∈ Δ, w k) ≤ (N : ℝ) * A.card * τ ^ 2 := by
    calc
      (∑ k ∈ Δ, w k) ≤ ∑ k ∈ Δ, τ ^ 2 * ‖F k‖ ^ 2 :=
        Finset.sum_le_sum hsmall_point
      _ = τ ^ 2 * ∑ k ∈ Δ, ‖F k‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ τ ^ 2 * ∑ k : ZMod N, ‖F k‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun k => sq_nonneg _) (sq_nonneg τ)
      _ = (N : ℝ) * A.card * τ ^ 2 := by
        rw [show (∑ k : ZMod N, ‖F k‖ ^ 2) = (N : ℝ) * A.card by
          simpa [F] using sum_norm_sq_cyclicFinsetFourier A]
        ring
  have hsmall_lower :
      -(∑ k ∈ Δ, w k) ≤
        ∑ k ∈ Δ, w k * (ZMod.stdAddChar (x * k)).re := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hre := stdAddChar_re_ge_neg_one (x * k)
    nlinarith [hw_nonneg k]
  have hsplit (v : ZMod N → ℝ) :
      (∑ k ∈ Γ, v k) + ∑ k ∈ Δ, v k = ∑ k : ZMod N, v k := by
    simpa [Γ, Δ, cyclicLargeSpectrum] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => τ ≤ ‖F k‖) v)
  have hreal :
      0 < (∑ k : ZMod N,
        cyclicFinsetFourier A k ^ 2 * conj (cyclicFinsetFourier A k) ^ 2 *
          ZMod.stdAddChar (x * k)).re := by
    have hbound :
        0 < (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 -
          ((N : ℝ) * A.card * τ ^ 2) := by
      linarith
    have hcombined :
        (1 / 2 : ℝ) * (A.card : ℝ) ^ 4 -
            ((N : ℝ) * A.card * τ ^ 2) ≤
          (∑ k ∈ Γ, w k * (ZMod.stdAddChar (x * k)).re) +
            ∑ k ∈ Δ, w k * (ZMod.stdAddChar (x * k)).re := by
      linarith [hlarge, hsmall_sum, hsmall_lower]
    rw [hsplit (fun k => w k * (ZMod.stdAddChar (x * k)).re)] at hcombined
    have hrewrite :
        (∑ k : ZMod N,
          cyclicFinsetFourier A k ^ 2 * conj (cyclicFinsetFourier A k) ^ 2 *
            ZMod.stdAddChar (x * k)).re =
          ∑ k : ZMod N, w k * (ZMod.stdAddChar (x * k)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_two_mul_conj_pow_two, Complex.re_ofReal_mul]
    rw [hrewrite]
    exact lt_of_lt_of_le hbound hcombined
  by_contra hx
  have hz := fourth_fourier_sum_eq_zero_of_not_mem A x hx
  rw [hz] at hreal
  norm_num at hreal
theorem finite_cyclic_bogolyubov_uniform
    {N : ℕ} [NeZero N] (q : ℕ) (hq : 1 ≤ q)
    (A : Finset (ZMod N)) (hA : A.Nonempty)
    (hdense : N ≤ q * A.card) (x : ZMod N)
    (hclose : ∀ k ∈ cyclicLargeSpectrum A
        ((A.card : ℝ) / (4 * q)),
      ‖ZMod.stdAddChar (x * k) - 1‖ ≤ (1 / 2 : ℝ)) :
    ZModInFourfoldDifference A x ∧
      (cyclicLargeSpectrum A ((A.card : ℝ) / (4 * q))).card ≤ 16 * q ^ 3 := by
  classical
  let a : ℝ := A.card
  let n : ℝ := N
  let qr : ℝ := q
  let den : ℝ := 4 * qr
  let τ : ℝ := a / den
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast hA.card_pos
  have hqr : 1 ≤ qr := by
    dsimp [qr]
    exact_mod_cast hq
  have hden : 0 < den := by
    dsimp [den]
    positivity
  have hdenseR : n ≤ qr * a := by
    dsimp [n, qr, a]
    exact_mod_cast hdense
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    positivity
  have hτA : τ ≤ a := by
    dsimp [τ]
    apply div_le_self (le_of_lt ha)
    dsimp [den]
    nlinarith
  have hsmall : 2 * (n * a * τ ^ 2) < a ^ 4 := by
    have hmul : n * a ≤ (qr * a) * a :=
      mul_le_mul_of_nonneg_right hdenseR (le_of_lt ha)
    calc
      2 * (n * a * τ ^ 2) ≤ 2 * ((qr * a) * a * τ ^ 2) := by
        gcongr
      _ = a ^ 4 / (8 * qr) := by
        dsimp [τ, den]
        field_simp
        ring
      _ < a ^ 4 := by
        apply div_lt_self (pow_pos ha 4)
        nlinarith
  have hmem : ZModInFourfoldDifference A x := by
    apply mem_fourfoldDifference_of_largeSpectrum_close A x hτ
    · simpa [a] using hτA
    · simpa [n, a, τ, den, qr] using hsmall
    · intro k hk
      exact hclose k (by simpa [τ, a, den, qr] using hk)
  have hspectrum := card_cyclicLargeSpectrum_mul_sq_le A hτ
  have hspectrum' :
      ((cyclicLargeSpectrum A τ).card : ℝ) * a ^ 2 ≤
        n * a * den ^ 2 := by
    calc
      ((cyclicLargeSpectrum A τ).card : ℝ) * a ^ 2 =
          (((cyclicLargeSpectrum A τ).card : ℝ) * τ ^ 2) * den ^ 2 := by
            dsimp [τ]
            field_simp
      _ ≤ (n * a) * den ^ 2 := by
        apply mul_le_mul_of_nonneg_right
        · simpa [n, a] using hspectrum
        · exact sq_nonneg den
  have hright : n * a * den ^ 2 ≤ (16 * qr ^ 3) * a ^ 2 := by
    calc
      n * a * den ^ 2 ≤ (qr * a) * a * den ^ 2 := by gcongr
      _ = (16 * qr ^ 3) * a ^ 2 := by
        dsimp [den]
        ring
  have hcardR : ((cyclicLargeSpectrum A τ).card : ℝ) ≤ 16 * qr ^ 3 := by
    have hprod := le_trans hspectrum' hright
    apply le_of_mul_le_mul_right (a := a ^ 2) (by simpa [mul_assoc] using hprod)
    exact pow_pos ha 2
  refine ⟨hmem, ?_⟩
  have hcardN : (cyclicLargeSpectrum A τ).card ≤ 16 * q ^ 3 := by
    dsimp [qr] at hcardR
    exact_mod_cast hcardR
  simpa [τ, a, den, qr] using hcardN
end Erdos336
end

-- MODULE EndpointCoreSmoothing
section
namespace Erdos336
lemma ZRepExactly.add
    {A : Set ℤ} {k l : ℕ} {x y : ℤ}
    (hx : ZRepExactly A k x) (hy : ZRepExactly A l y) :
    ZRepExactly A (k + l) (x + y) := by
  obtain ⟨xs, hxslen, hxsmem, hxssum⟩ := hx
  obtain ⟨ys, hyslen, hysmem, hyssum⟩ := hy
  refine ⟨xs ++ ys, by simp [hxslen, hyslen], ?_, by simp [hxssum, hyssum]⟩
  intro z hz
  simp only [List.mem_append] at hz
  exact hz.elim (hxsmem z) (hysmem z)
lemma zRepExactly_replicate
    {A : Set ℤ} {x : ℤ} (hx : x ∈ A) (k : ℕ) :
    ZRepExactly A k ((k : ℤ) * x) := by
  refine ⟨List.replicate k x, by simp, ?_, ?_⟩
  · intro z hz
    simpa using (List.mem_replicate.mp hz).2 ▸ hx
  · simp
theorem represented_core_iterate
    {A : Set ℤ} {a : ℤ} {M t r u : ℕ}
    (hcore : ∀ s : ℕ, s ≤ M → ZRepExactly A t (a + (s : ℤ)))
    (hu : u ≤ r * M) :
    ZRepExactly A (r * t) ((r : ℤ) * a + (u : ℤ)) := by
  induction r generalizing u with
  | zero =>
      have hu0 : u = 0 := by omega
      subst u
      exact ⟨[], by simp, by simp, by simp⟩
  | succ r ih =>
      by_cases huM : u ≤ M
      · have hleft := ih (u := 0) (by simp)
        have hright := hcore u huM
        have hadd := hleft.add hright
        convert hadd using 1
        · simp [Nat.succ_mul]
        · push_cast
          ring
      · have hMu : M ≤ u := Nat.le_of_lt (Nat.lt_of_not_ge huM)
        have hrem : u - M ≤ r * M := by
          rw [Nat.sub_le_iff_le_add]
          simpa [Nat.succ_mul, add_comm] using hu
        have hleft := ih hrem
        have hright := hcore M le_rfl
        have hadd := hleft.add hright
        convert hadd using 1
        · simp [Nat.succ_mul]
        · push_cast
          rw [Nat.cast_sub hMu]
          ring
lemma exists_endpoint_core_decomposition
    {k L M u : ℕ} (hLM : L ≤ M) (hu : u ≤ k * L + M) :
    ∃ j s : ℕ, j ≤ k ∧ s ≤ M ∧ u = j * L + s := by
  induction k generalizing u with
  | zero =>
      exact ⟨0, u, by simp, by simpa using hu, by simp⟩
  | succ k ih =>
      by_cases huM : u ≤ M
      · exact ⟨0, u, by simp, huM, by simp⟩
      · have hLu : L ≤ u := by omega
        have hsub : u - L ≤ k * L + M := by
          rw [Nat.succ_mul] at hu
          omega
        obtain ⟨j, s, hj, hs, heq⟩ := ih hsub
        refine ⟨j + 1, s, by omega, hs, ?_⟩
        calc
          u = (u - L) + L := (Nat.sub_add_cancel hLu).symm
          _ = (j * L + s) + L := by rw [heq]
          _ = (j + 1) * L + s := by ring
theorem endpoint_core_smoothing
    {A : Set ℤ} {a p : ℤ} {M L t r k u : ℕ}
    (hp : p ∈ A) (hq : p + (L : ℤ) ∈ A)
    (hcore : ∀ s : ℕ, s ≤ M → ZRepExactly A t (a + (s : ℤ)))
    (hLM : L ≤ r * M) (hu : u ≤ k * L + r * M) :
    ZRepExactly A (r * t + k)
      ((r : ℤ) * a + (k : ℤ) * p + (u : ℤ)) := by
  obtain ⟨j, s, hjk, hsrM, hujs⟩ :=
    exists_endpoint_core_decomposition hLM (by simpa [add_comm] using hu)
  have hcoreRep := represented_core_iterate (r := r) hcore hsrM
  have hpRep := zRepExactly_replicate hp (k - j)
  have hqRep := zRepExactly_replicate hq j
  have hsum := (hcoreRep.add hpRep).add hqRep
  convert hsum using 1
  · omega
  · rw [hujs]
    push_cast
    have hkj : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hjk
    rw [Int.natCast_sub hjk]
    ring
end Erdos336
end

-- MODULE ReflectedBogolyubovBridge
section
namespace Erdos336
def InFourfoldDifference (C : Set ℤ) (x : ℤ) : Prop :=
  ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C, ∃ d ∈ C, x = a + b - c - d
theorem reflected_fourfoldDifference_rep
    {D C : Set ℤ} {u x : ℤ} {h : ℕ}
    (hC : ∀ a ∈ C, ZRepExactly D h a)
    (hreflect : ∀ a ∈ C, ZRepExactly D h (u - a))
    (hx : InFourfoldDifference C x) :
    ZRepExactly D (4 * h) (2 * u + x) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hx
  have hab := (hC a ha).add (hC b hb)
  have hcd := (hreflect c hc).add (hreflect d hd)
  have hsum := hab.add hcd
  convert hsum using 1
  · omega
  · ring
end Erdos336
end

-- MODULE CyclicIntegerLift
section
namespace Erdos336
open Finset
def integerResidues (N : ℕ) (C : Finset ℤ) : Finset (ZMod N) :=
  C.image fun z : ℤ => (z : ZMod N)
theorem card_integerResidues_eq {N : ℕ} (C : Finset ℤ)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z < (N : ℤ)) :
    (integerResidues N C).card = C.card := by
  classical
  rw [integerResidues, Finset.card_image_iff]
  intro a ha b hb hab
  apply CharP.intCast_injOn_Ico (ZMod N) N
  · exact ⟨hC a ha |>.1, hC a ha |>.2⟩
  · exact ⟨hC b hb |>.1, hC b hb |>.2⟩
  · exact hab
theorem lift_short_fourfoldDifference
    {N : ℕ} [NeZero N] {C : Finset ℤ} {L R x : ℤ}
    (_hL : 0 ≤ L) (_hR : 0 ≤ R)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z ≤ L)
    (hsize : R + 2 * L < (N : ℤ))
    (hxbound : |x| ≤ R)
    (hx : ZModInFourfoldDifference (integerResidues N C) (x : ZMod N)) :
    InFourfoldDifference (C : Set ℤ) x := by
  classical
  obtain ⟨az, haz, bz, hbz, cz, hcz, dz, hdz, heq⟩ := hx
  obtain ⟨a, haC, rfl⟩ := Finset.mem_image.mp haz
  obtain ⟨b, hbC, rfl⟩ := Finset.mem_image.mp hbz
  obtain ⟨c, hcC, rfl⟩ := Finset.mem_image.mp hcz
  obtain ⟨d, hdC, rfl⟩ := Finset.mem_image.mp hdz
  have hdvd : (N : ℤ) ∣ (a + b - c - d) - x := by
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub x (a + b - c - d) N).mp
      (by simpa using heq)
  have hab := abs_le.mp hxbound
  have ha := hC a haC
  have hb := hC b hbC
  have hc := hC c hcC
  have hd := hC d hdC
  have hrange : |(a + b - c - d) - x| < (N : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hzero : (a + b - c - d) - x = 0 := by
    by_contra hne
    have hlower := Int.le_abs_of_dvd hne hdvd
    omega
  exact ⟨a, by simpa using haC, b, by simpa using hbC,
    c, by simpa using hcC, d, by simpa using hdC, by omega⟩
theorem local_integer_bogolyubov
    {N : ℕ} [NeZero N] (q : ℕ) (hq : 1 ≤ q)
    {C : Finset ℤ} {L R : ℤ}
    (hCne : C.Nonempty) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hC : ∀ z ∈ C, 0 ≤ z ∧ z ≤ L)
    (hsize : R + 2 * L < (N : ℤ))
    (hdense : N ≤ q * C.card) :
    let A := integerResidues N C
    let Γ := cyclicLargeSpectrum A ((A.card : ℝ) / (4 * q))
    Γ.card ≤ 16 * q ^ 3 ∧
      ∀ x : ℤ, |x| ≤ R →
        (∀ k ∈ Γ,
          ‖ZMod.stdAddChar ((x : ZMod N) * k) - 1‖ ≤ (1 / 2 : ℝ)) →
        InFourfoldDifference (C : Set ℤ) x := by
  classical
  dsimp only
  have hClt : ∀ z ∈ C, 0 ≤ z ∧ z < (N : ℤ) := by
    intro z hz
    have hz' := hC z hz
    constructor
    · exact hz'.1
    · omega
  have hcard := card_integerResidues_eq C hClt
  have hAne : (integerResidues N C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have : (integerResidues N C).card = 0 := by simp [hempty]
    rw [hcard, Finset.card_eq_zero] at this
    exact hCne.ne_empty this
  have hdenseA : N ≤ q * (integerResidues N C).card := by
    simpa [hcard] using hdense
  let Γ := cyclicLargeSpectrum (integerResidues N C)
    (((integerResidues N C).card : ℝ) / (4 * q))
  have hcardΓ : Γ.card ≤ 16 * q ^ 3 := by
    obtain ⟨_, hc⟩ := finite_cyclic_bogolyubov_uniform q hq
      (integerResidues N C) hAne hdenseA (0 : ZMod N) (by
        intro k hk
        simp)
    simpa [Γ] using hc
  refine ⟨by simpa [Γ] using hcardΓ, ?_⟩
  intro x hxbound hclose
  have hmod :
      ZModInFourfoldDifference (integerResidues N C) (x : ZMod N) := by
    obtain ⟨hm, _⟩ := finite_cyclic_bogolyubov_uniform q hq
      (integerResidues N C) hAne hdenseA (x : ZMod N) (by
        intro k hk
        exact hclose k (by simpa [Γ] using hk))
    exact hm
  exact lift_short_fourfoldDifference hL hR hC hsize hxbound hmod
end Erdos336
end

-- MODULE LocalBohrFromSyndetic
section
namespace Erdos336
open scoped BigOperators
lemma stdAddChar_int_zsmul_toAddCircle
    {N : ℕ} [NeZero N] (x : ℤ) (k : ZMod N) :
    ((AddCircle.toCircle (x • ZMod.toAddCircle k) : Circle) : ℂ) =
      ZMod.stdAddChar ((x : ZMod N) * k) := by
  rw [ZMod.stdAddChar_apply]
  have hcirc : AddCircle.toCircle (x • ZMod.toAddCircle k) =
      ZMod.toCircle ((x : ZMod N) * k) := by
    change AddCircle.toCircle (x • ZMod.toAddCircle k) =
      AddCircle.toCircle (ZMod.toAddCircle ((x : ZMod N) * k))
    congr 1
    rw [← AddMonoidHom.map_zsmul ZMod.toAddCircle x k]
    congr 1
    simp [zsmul_eq_mul]
  rw [hcirc]
theorem exists_padded_enumeration {α : Type*} [Inhabited α]
    (Γ : Finset α) {d : ℕ} (_hd : 0 < d) (hcard : Γ.card ≤ d) :
    ∃ e : Fin d → α, ∀ k ∈ Γ, ∃ j : Fin d, e j = k := by
  classical
  let e : Fin d → α := fun j =>
    if hj : j.val < Γ.card then
      ((Γ.equivFin).symm ⟨j.val, hj⟩).val
    else default
  refine ⟨e, ?_⟩
  intro k hk
  let i : Fin Γ.card := Γ.equivFin ⟨k, hk⟩
  let j : Fin d := Fin.castLE hcard i
  refine ⟨j, ?_⟩
  have hjlt : j.val < Γ.card := i.isLt
  simp only [e, dif_pos hjlt, j]
  exact congrArg Subtype.val ((Γ.equivFin).symm_apply_apply ⟨k, hk⟩)
theorem exists_local_bohr_data_of_exactPowerEventuallySyndetic
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hsynd : ExactPowerEventuallySyndetic D c h) :
    let s := h + 1
    let q := 4 * s ^ 2
    let d := 16 * q ^ 3
    ∀ R : ℕ, ∃ θ : Fin d → AddCircle (1 : ℝ), ∃ center : ℤ,
      ∀ x : ℤ, x.natAbs ≤ R →
        (∀ j : Fin d,
          ‖((AddCircle.toCircle (x • θ j) : Circle) : ℂ) - 1‖ ≤
            (1 / 2 : ℝ)) →
        ZRepExactly D (4 * h) (center + x) := by
  dsimp only
  intro R
  classical
  obtain ⟨N₀, htail⟩ := hsynd
  let s : ℕ := h + 1
  let q : ℕ := 4 * s ^ 2
  let d : ℕ := 16 * q ^ 3
  let T : ℕ := R + 1
  let len : ℕ := s ^ 2 * T
  let F : Finset ℤ := (Finset.range s).image fun j : ℕ => (j : ℤ) * c
  let J : Finset ℤ := Finset.Ico N₀ (N₀ + (len : ℤ))
  let S : Set ℤ := {n | ZRepExactly D h n}
  have hspos : 0 < s := by simp [s]
  have hTpos : 0 < T := by simp [T]
  have hlenpos : 0 < len := by
    dsimp [len]
    positivity
  have hFne : F.Nonempty := by
    refine ⟨0, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨0, ?_, by simp⟩
    simp [s]
  have hFcard : F.card ≤ s := by
    simpa [F] using
      (Finset.card_image_le (s := Finset.range s)
        (f := fun j : ℕ => (j : ℤ) * c))
  have hcoverJ : ∀ n ∈ J, ∃ f ∈ F, n - f ∈ S := by
    intro n hn
    have hn0 : N₀ ≤ n := (Finset.mem_Ico.mp hn).1
    obtain ⟨j, hjh, hjrep⟩ := htail n hn0
    refine ⟨(j : ℤ) * c, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨j, by simpa [s] using Nat.lt_succ_iff.mpr hjh, rfl⟩
    · exact hjrep
  obtain ⟨f₀, hf₀F, X, hX, hXcard⟩ :=
    exists_large_shift_piece hFne hcoverJ
  let u : ℤ := 2 * N₀ + (len : ℤ) - f₀
  have hXS : ∀ x ∈ X, x ∈ S := fun x hx => (hX x hx).1
  have hrefcover : ∀ x ∈ X, ∃ f ∈ F, u - x - f ∈ S := by
    intro x hx
    have hxJ := (hX x hx).2
    have hxupper : x + f₀ < N₀ + (len : ℤ) := (Finset.mem_Ico.mp hxJ).2
    have htailux : N₀ ≤ u - x := by
      dsimp [u]
      omega
    obtain ⟨j, hjh, hjrep⟩ := htail (u - x) htailux
    refine ⟨(j : ℤ) * c, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      exact ⟨j, by simpa [s] using Nat.lt_succ_iff.mpr hjh, rfl⟩
    · change ZRepExactly D h (u - x - (j : ℤ) * c)
      exact hjrep
  obtain ⟨f₁, hf₁F, C, hC, hCcard⟩ :=
    exists_large_reflected_piece hFne hXS hrefcover
  let v : ℤ := u - f₁
  have hJcard : J.card = len := by
    dsimp [J]
    rw [Int.card_Ico]
    simp
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  have hTcard : T ≤ (J.card / F.card) / F.card := by
    apply (Nat.le_div_iff_mul_le hFpos).2
    apply (Nat.le_div_iff_mul_le hFpos).2
    rw [hJcard]
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left T hFcard) hFcard
    convert hmul using 1; simp [len]; ring
  have hCbig : T ≤ C.card :=
    le_trans hTcard (le_trans (Nat.div_le_div_right hXcard) hCcard)
  let base : ℤ := N₀ - f₀
  let C' : Finset ℤ := C.image fun x => x - base
  have hC'card : C'.card = C.card := by
    apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    exact sub_left_injective hab
  let L : ℕ := len - 1
  have hC'bound : ∀ z ∈ C', 0 ≤ z ∧ z ≤ (L : ℤ) := by
    intro z hz
    obtain ⟨x, hxC, rfl⟩ := Finset.mem_image.mp hz
    have hxX := (hC x hxC).1
    have hxJ := (hX x hxX).2
    have hxlo := (Finset.mem_Ico.mp hxJ).1
    have hxhi := (Finset.mem_Ico.mp hxJ).2
    dsimp [base, L]
    have hlen_cast : ((len - 1 : ℕ) : ℤ) = (len : ℤ) - 1 := by omega
    rw [hlen_cast]
    constructor <;> omega
  let modulus : ℕ := R + 2 * L + 1
  have hmodpos : 0 < modulus := by simp [modulus]
  let : NeZero modulus := ⟨Nat.ne_of_gt hmodpos⟩
  have hsize : (R : ℤ) + 2 * (L : ℤ) < (modulus : ℤ) := by
    dsimp [modulus]
    omega
  have hC'ne : C'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hz : C'.card = 0 := by simp [hempty]
    rw [hC'card] at hz
    have : T ≤ 0 := by simp [hz] at hCbig
    omega
  have hRlen : R ≤ len := by
    have hsquare : 1 ≤ s ^ 2 := by
      have hm := Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ s by omega)
      simpa [pow_two] using hm
    have hTlen : T ≤ len := by
      dsimp [len]
      have hm := Nat.mul_le_mul_right T hsquare
      simpa [mul_comm] using hm
    exact le_trans (by simp [T]) hTlen
  have hdense : modulus ≤ q * C'.card := by
    have hlenC : len ≤ s ^ 2 * C'.card := by
      dsimp [len]
      exact Nat.mul_le_mul_left (s ^ 2) (by simpa [hC'card] using hCbig)
    have hmod3 : modulus ≤ 3 * len := by
      dsimp [modulus, L]
      omega
    have h3len : 3 * len ≤ q * C'.card := by
      calc
        3 * len ≤ 3 * (s ^ 2 * C'.card) := Nat.mul_le_mul_left 3 hlenC
        _ ≤ (4 * s ^ 2) * C'.card := by ring_nf; omega
        _ = q * C'.card := by rfl
    exact le_trans hmod3 h3len
  have hqpos : 1 ≤ q := by
    dsimp [q]
    have : 1 ≤ s ^ 2 := by
      have hm := Nat.mul_le_mul (show 1 ≤ s by omega) (show 1 ≤ s by omega)
      simpa [pow_two] using hm
    omega
  obtain ⟨hΓcard, hΓlocal⟩ := local_integer_bogolyubov q hqpos
    hC'ne (by omega : (0 : ℤ) ≤ (L : ℤ)) (by omega : (0 : ℤ) ≤ (R : ℤ))
    hC'bound hsize hdense
  let A := integerResidues modulus C'
  let Γ := cyclicLargeSpectrum A ((A.card : ℝ) / (4 * q))
  have hdpos : 0 < d := by
    dsimp [d]
    positivity
  obtain ⟨e, he⟩ := exists_padded_enumeration Γ hdpos (by
    simpa [Γ, A] using hΓcard)
  let θ : Fin d → AddCircle (1 : ℝ) := fun j => ZMod.toAddCircle (e j)
  refine ⟨θ, 2 * v, ?_⟩
  intro x hxR hphase
  have hclose : ∀ k ∈ Γ,
      ‖ZMod.stdAddChar ((x : ZMod modulus) * k) - 1‖ ≤ (1 / 2 : ℝ) := by
    intro k hk
    obtain ⟨j, hj⟩ := he k hk
    have hp := hphase j
    dsimp [θ] at hp
    rw [hj, stdAddChar_int_zsmul_toAddCircle] at hp
    exact hp
  have hxabs : |x| ≤ (R : ℤ) := by
    calc
      |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
      _ ≤ (R : ℤ) := by exact_mod_cast hxR
  have hdiffC' : InFourfoldDifference (C' : Set ℤ) x := by
    apply hΓlocal x hxabs
    intro k hk
    exact hclose k (by simpa [Γ, A] using hk)
  have hdiffC : InFourfoldDifference (C : Set ℤ) x := by
    obtain ⟨a', ha', b', hb', c', hc', d', hd', heq⟩ := hdiffC'
    obtain ⟨a, haC, haeq⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hbC, hbeq⟩ := Finset.mem_image.mp hb'
    obtain ⟨cc, hcC, hceq⟩ := Finset.mem_image.mp hc'
    obtain ⟨dd, hdC, hdeq⟩ := Finset.mem_image.mp hd'
    refine ⟨a, by simpa using haC, b, by simpa using hbC,
      cc, by simpa using hcC, dd, by simpa using hdC, ?_⟩
    subst a'; subst b'; subst c'; subst d'
    linear_combination heq
  apply reflected_fourfoldDifference_rep
    (C := (C : Set ℤ)) (u := v)
  · intro a ha
    exact (hC a (by simpa using ha)).2.1
  · intro a ha
    exact (hC a (by simpa using ha)).2.2
  · exact hdiffC
end Erdos336
end

-- MODULE PiecewiseBohrTransfer
section
namespace Erdos336.PiecewiseBohrTransfer
def ThickZ (T : Set ℤ) : Prop :=
  ∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, a + x ∈ T
def AddFinite (P : Set ℤ) (S : Finset ℤ) : Set ℤ :=
  {n | ∃ p ∈ P, ∃ s ∈ S, n = p + s}
theorem thick_addFinite_of_patch_cover
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P : Set ℤ} {S : Finset ℤ}
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) :
    ThickZ (AddFinite P S) := by
  intro F
  let Q : Finset ℤ := (F ×ˢ S).image (fun z : ℤ × ℤ => z.1 - z.2)
  obtain ⟨a, ha⟩ := hT Q
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨s, hs, hU⟩ := hcover (a + x)
  have hxs : x - s ∈ Q := by
    apply Finset.mem_image.mpr
    exact ⟨(x, s), Finset.mem_product.mpr ⟨hx, hs⟩, rfl⟩
  have hmemT : (a + x) - s ∈ T := by
    convert ha (x - s) hxs using 1; ring
  have hmemP : (a + x) - s ∈ P := hpatch ((a + x) - s) hU hmemT
  exact ⟨(a + x) - s, hmemP, s, hs, by ring⟩
def Rep (D : Set ℤ) (k : ℕ) (n : ℤ) : Prop :=
  ∃ xs : List ℤ,
    xs.length = k ∧ (∀ x ∈ xs, x ∈ D) ∧ xs.sum = n
def RepThick (D : Set ℤ) (k : ℕ) : Prop :=
  ∀ F : Finset ℤ, ∃ a : ℤ, ∀ x ∈ F, Rep D k (a + x)
theorem repThick_of_patch_cover
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P D : Set ℤ}
    {S : Finset ℤ} {q k : ℕ}
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U)
    (hPrep : ∀ p ∈ P, Rep D q p)
    (hSrep : ∀ s ∈ S, Rep D k s) :
    RepThick D (q + k) := by
  have hsumThick : ThickZ (AddFinite P S) :=
    thick_addFinite_of_patch_cover hT hpatch hcover
  intro F
  obtain ⟨a, ha⟩ := hsumThick F
  refine ⟨a, ?_⟩
  intro x hx
  obtain ⟨p, hp, s, hs, hpx⟩ := ha x hx
  obtain ⟨ps, hpslen, hpsmem, hpsum⟩ := hPrep p hp
  obtain ⟨ss, hsslen, hssmem, hssum⟩ := hSrep s hs
  refine ⟨ps ++ ss, ?_, ?_, ?_⟩
  · simp [hpslen, hsslen]
  · intro y hy
    simp only [List.mem_append] at hy
    exact hy.elim (hpsmem y) (hssmem y)
  · simp [hpsum, hssum, hpx]
end Erdos336.PiecewiseBohrTransfer
end

-- MODULE LocalBohrReassembly
section
namespace Erdos336
open PiecewiseBohrTransfer
theorem piecewise_patch_of_local_orbit_patterns
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {U : Set K} {P : Set ℤ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hlocal : ∀ R : ℕ, ∃ c : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → φ x ∈ U → x + c ∈ P) :
    ∃ W : Set K, ∃ T : Set ℤ,
      IsOpen W ∧ W.Nonempty ∧ ThickZ T ∧
      ∀ n : ℤ, φ n ∈ W → n ∈ T → n ∈ P := by
  choose c hc using hlocal
  obtain ⟨z, σ, hσmono, hσlim⟩ :=
    CompactSpace.tendsto_subseq (fun R : ℕ => φ (c R))
  obtain ⟨u, huU⟩ := hUne
  obtain ⟨ε, hεpos, hballU⟩ := (Metric.isOpen_iff.mp hUopen) u huU
  have hthird : 0 < ε / 3 := by positivity
  have hconv : ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ‖φ (c (σ j)) - z‖ < ε / 3 := by
    rw [NormedAddCommGroup.tendsto_atTop] at hσlim
    simpa [Function.comp_def] using hσlim (ε / 3) hthird
  obtain ⟨J, hJ⟩ := hconv
  let W : Set K := Metric.ball (z + u) (ε / 3)
  let T : Set ℤ := {n | ∃ j : ℕ, J ≤ j ∧ ∃ x : ℤ,
    x.natAbs ≤ σ j ∧ n = x + c (σ j)}
  refine ⟨W, T, Metric.isOpen_ball, ?_, ?_, ?_⟩
  · exact ⟨z + u, Metric.mem_ball_self hthird⟩
  · intro F
    let R : ℕ := F.sup Int.natAbs
    let j : ℕ := max J R
    refine ⟨c (σ j), ?_⟩
    intro x hxF
    have hxR : x.natAbs ≤ R := Finset.le_sup hxF
    have hjJ : J ≤ j := le_max_left _ _
    have hRj : R ≤ j := le_max_right _ _
    have hjσ : j ≤ σ j := hσmono.le_apply
    refine ⟨j, hjJ, x, ?_, by omega⟩
    omega
  · intro n hnW hnT
    obtain ⟨j, hjJ, x, hxσ, rfl⟩ := hnT
    apply hc (σ j) x hxσ
    apply hballU
    have hshift : ‖φ (c (σ j)) - z‖ < ε / 3 := hJ j hjJ
    have hnclose : ‖φ (x + c (σ j)) - (z + u)‖ < ε / 3 := by
      simpa [W, Metric.mem_ball, dist_eq_norm] using hnW
    have hid : φ x - u =
        (φ (x + c (σ j)) - (z + u)) + (z - φ (c (σ j))) := by
      simp only [map_add]
      abel
    rw [Metric.mem_ball, dist_eq_norm, hid]
    calc
      ‖φ (x + c (σ j)) - (z + u) + (z - φ (c (σ j)))‖
          ≤ ‖φ (x + c (σ j)) - (z + u)‖ + ‖z - φ (c (σ j))‖ := norm_add_le _ _
      _ < ε / 3 + ε / 3 := by
        gcongr
        calc
          ‖z - φ (c (σ j))‖ = ‖φ (c (σ j)) - z‖ := norm_sub_rev _ _
          _ < ε / 3 := hshift
      _ < ε := by linarith
end Erdos336
end

-- MODULE CompactProjection
section
namespace Erdos336
open scoped Pointwise
private lemma mem_nsmul_of_zRep
    {D : Set ℤ} {M : ℕ} {s : ℤ} (hs : ZRepExactly D M s) :
    s ∈ M • D := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hs
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → D := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = s
  rw [List.ofFn_get]
  exact hxsum
private lemma compact_nsmul
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] {A : Set K} (hA : IsCompact A) :
    ∀ M : ℕ, IsCompact (M • A) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
      rw [succ_nsmul]
      exact ih.add hA
theorem dense_image_int_tail
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ) (N : ℤ) :
    Dense (φ '' {n : ℤ | N ≤ n}) := by
  let α : K := φ 1
  have hmap (z : ℤ) : φ z = z • α := by
    dsimp [α]
    rw [← map_zsmul]
    simp
  have hdenseNat : Dense (Set.range (fun k : ℕ => k • α)) := by
    rw [dense_iff_closure_eq]
    rw [← closure_range_zsmul_eq_nsmul α]
    have hz : Set.range (fun z : ℤ => z • α) = Set.range φ := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, hmap z⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, (hmap z).symm⟩
    rw [hz]
    exact (dense_iff_closure_eq.mp hdense)
  let N0 : ℕ := N.toNat
  have hshift : Dense ((φ (N0 : ℤ)) +ᵥ Set.range (fun k : ℕ => k • α)) :=
    hdenseNat.vadd (φ (N0 : ℤ))
  apply hshift.mono
  intro y hy
  obtain ⟨z, ⟨k, rfl⟩, rfl⟩ := hy
  refine ⟨(N0 : ℤ) + k, ?_, ?_⟩
  · change N ≤ (N0 : ℤ) + (k : ℤ)
    have hNN0 : N ≤ (N0 : ℤ) := by
      rcases le_total 0 N with hNpos | hNneg
      · dsimp [N0]
        rw [Int.toNat_of_nonneg hNpos]
      · have hz : (0 : ℤ) ≤ (N0 : ℤ) := by positivity
        omega
    omega
  · rw [map_add]
    congr 1
    simpa using hmap (k : ℤ)
private lemma zRep_union_extra_of_oneExtra
    {D : Set ℤ} {c n : ℤ} {h : ℕ}
    (hrep : ∃ j : ℕ, j ≤ h ∧
      ZRepExactly D (h - j) (n - (j : ℤ) * c)) :
    ZRepExactly (D ∪ {c}) h n := by
  obtain ⟨j, hjh, xs, hlen, hxmem, hxsum⟩ := hrep
  let ys := xs ++ List.replicate j c
  refine ⟨ys, ?_, ?_, ?_⟩
  · simp [ys, hlen]
    omega
  · intro x hx
    simp only [ys, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact Or.inl (hxmem x hx)
    · exact Or.inr rfl
  · simp [ys, hxsum]
theorem closed_parent_power_eq_univ_of_eventuallyWithOneExtra
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {D : Set ℤ} {c : ℤ} {h : ℕ}
    (hparent : EventuallyWithOneExtra D c h) :
    h • (closure (φ '' D) ∪ {φ c}) = (Set.univ : Set K) := by
  obtain ⟨N, hN⟩ := hparent
  let E : Set K := closure (φ '' D) ∪ {φ c}
  have hcompactE : IsCompact E :=
    isClosed_closure.isCompact.union (isCompact_singleton)
  have hcompactC : IsCompact (h • E) := compact_nsmul hcompactE h
  have hclosedC : IsClosed (h • E) := hcompactC.isClosed
  have htail : φ '' {n : ℤ | N ≤ n} ⊆ h • E := by
    rintro y ⟨n, hn, rfl⟩
    have hnrep : ZRepExactly (D ∪ {c}) h n :=
      zRep_union_extra_of_oneExtra (hN n hn)
    have hnmem : n ∈ h • (D ∪ {c}) := mem_nsmul_of_zRep hnrep
    have himage : φ n ∈ h • (φ '' (D ∪ {c})) := by
      rw [← Set.image_nsmul φ (D ∪ {c}) h]
      exact ⟨n, hnmem, rfl⟩
    apply Set.nsmul_subset_nsmul_left ?_ himage
    intro z hz
    obtain ⟨a, ha, rfl⟩ := hz
    rcases ha with ha | rfl
    · exact Or.inl (subset_closure ⟨a, ha, rfl⟩)
    · exact Or.inr rfl
  apply Set.eq_univ_of_forall
  intro y
  have hdTail := dense_image_int_tail φ hdense N
  have hyclosure : y ∈ closure (φ '' {n : ℤ | N ≤ n}) :=
    dense_iff_closure_eq.mp hdTail ▸ Set.mem_univ y
  exact hclosedC.closure_subset_iff.mpr htail hyclosure
theorem closed_power_eq_univ_of_eventuallyExactlyZ
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {D : Set ℤ} {M : ℕ} (hD : EventuallyExactlyZ D M) :
    M • closure (φ '' D) = (Set.univ : Set K) := by
  obtain ⟨N, hN⟩ := hD
  let C : Set K := M • closure (φ '' D)
  have hcompactE : IsCompact (closure (φ '' D)) :=
    isClosed_closure.isCompact
  have hcompactC : IsCompact C := compact_nsmul hcompactE M
  have hclosedC : IsClosed C := hcompactC.isClosed
  have htail : φ '' {n : ℤ | N ≤ n} ⊆ C := by
    rintro y ⟨n, hn, rfl⟩
    have hnrep := hN n hn
    have hnmem : n ∈ M • D := mem_nsmul_of_zRep hnrep
    have himage : φ n ∈ M • (φ '' D) := by
      rw [← Set.image_nsmul φ D M]
      exact ⟨n, hnmem, rfl⟩
    exact Set.nsmul_subset_nsmul_left subset_closure himage
  apply Set.eq_univ_of_forall
  intro y
  have hdTail := dense_image_int_tail φ hdense N
  have hyclosure : y ∈ closure (φ '' {n : ℤ | N ≤ n}) :=
    dense_iff_closure_eq.mp hdTail ▸ Set.mem_univ y
  exact hclosedC.closure_subset_iff.mpr htail hyclosure
end Erdos336
end

-- MODULE Basic
section
namespace Erdos336
def RepresentsExactly (A : Set ℕ) (k n : ℕ) : Prop :=
  ∃ xs : List ℕ,
    xs.length = k ∧
    (∀ x ∈ xs, x ∈ A) ∧
    xs.sum = n
def EventuallyExactly (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → RepresentsExactly A k n
def EventuallyAtMost (A : Set ℕ) (r : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ k : ℕ, k ≤ r ∧ RepresentsExactly A k n
def HasExactOrder (A : Set ℕ) (k : ℕ) : Prop :=
  EventuallyExactly A k ∧ ∀ j : ℕ, j < k → ¬ EventuallyExactly A j
def Admissible (r k : ℕ) : Prop :=
  ∃ A : Set ℕ, EventuallyAtMost A r ∧ HasExactOrder A k
def IsExtremalFunction (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    Admissible r (h r) ∧ ∀ k : ℕ, Admissible r k → k ≤ h r
def HasProblem336Value (c : ℝ) : Prop :=
  (∃ h : ℕ → ℕ, IsExtremalFunction h) ∧
    ∀ h : ℕ → ℕ, IsExtremalFunction h →
      Filter.Tendsto (fun r : ℕ => (h r : ℝ) / (r : ℝ) ^ 2)
        Filter.atTop (nhds c)
theorem extremalFunction_unique_on_ge_two
    {h₁ h₂ : ℕ → ℕ} (H₁ : IsExtremalFunction h₁)
    (H₂ : IsExtremalFunction h₂) {r : ℕ} (hr : 2 ≤ r) :
    h₁ r = h₂ r := by
  apply Nat.le_antisymm
  · exact (H₂ r hr).2 (h₁ r) (H₁ r hr).1
  · exact (H₁ r hr).2 (h₂ r) (H₂ r hr).1
theorem eventuallyExactly_of_eventuallyAtMost_of_zero
    {A : Set ℕ} {r : ℕ} (hA : EventuallyAtMost A r) (hzero : 0 ∈ A) :
    EventuallyExactly A r := by
  obtain ⟨N, hN⟩ := hA
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, hkr, xs, hlen, hmem, hsum⟩ := hN n hn
  refine ⟨xs ++ List.replicate (r - k) 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hlen, List.length_replicate]
    omega
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact hmem x hx
    · exact hzero
  · simp only [List.sum_append, hsum, List.sum_replicate, smul_eq_mul,
      mul_zero, add_zero]
theorem exactOrder_le_atMostOrder_of_zero
    {A : Set ℕ} {r k : ℕ} (hatMost : EventuallyAtMost A r)
    (hexact : HasExactOrder A k) (hzero : 0 ∈ A) : k ≤ r := by
  by_contra hnot
  have hrk : r < k := Nat.lt_of_not_ge hnot
  exact (hexact.2 r hrk) (eventuallyExactly_of_eventuallyAtMost_of_zero hatMost hzero)
theorem zero_not_mem_of_admissible_of_lt
    {r k : ℕ} (hrk : r < k) {A : Set ℕ}
    (hA : EventuallyAtMost A r ∧ HasExactOrder A k) : 0 ∉ A := by
  intro hzero
  exact (Nat.not_le_of_gt hrk)
    (exactOrder_le_atMostOrder_of_zero hA.1 hA.2 hzero)
section FiniteDictionary
variable {G : Type*} [AddCommGroup G]
def GroupRepExactly (A : Set G) (k : ℕ) (x : G) : Prop :=
  ∃ xs : List G, xs.length = k ∧ (∀ y ∈ xs, y ∈ A) ∧ xs.sum = x
def GroupRepAtMost (A : Set G) (k : ℕ) (x : G) : Prop :=
  ∃ j ≤ k, GroupRepExactly A j x
def ShiftToZero (A : Set G) (e : G) : Set G :=
  {y | y + e ∈ A}
lemma zero_mem_shiftToZero {A : Set G} {e : G} (he : e ∈ A) :
    0 ∈ ShiftToZero A e := by
  simpa [ShiftToZero]
lemma sum_map_sub_right (xs : List G) (e : G) :
    (xs.map (fun x => x - e)).sum = xs.sum - xs.length • e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      simp [add_smul]
      abel
lemma sum_map_add_right (xs : List G) (e : G) :
    (xs.map (fun x => x + e)).sum = xs.sum + xs.length • e := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      simp [add_smul]
      abel
theorem groupRepExactly_shift_iff {A : Set G} {e x : G} {k : ℕ} :
    GroupRepExactly A k x ↔
      GroupRepExactly (ShiftToZero A e) k (x - k • e) := by
  constructor
  · rintro ⟨xs, hlen, hmem, hsum⟩
    refine ⟨xs.map (fun z => z - e), by simp [hlen], ?_, ?_⟩
    · intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [ShiftToZero, Set.mem_ofPred_eq, sub_add_cancel]
      exact hmem z hz
    · simpa [hlen, hsum] using sum_map_sub_right xs e
  · rintro ⟨ys, hlen, hmem, hsum⟩
    refine ⟨ys.map (fun z => z + e), by simp [hlen], ?_, ?_⟩
    · intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hmem y hy
    · rw [sum_map_add_right, hlen, hsum]
      simp
theorem groupRepExactly_of_atMost_of_zero {A : Set G} {k : ℕ} {x : G}
    (h : GroupRepAtMost A k x) (hzero : 0 ∈ A) :
    GroupRepExactly A k x := by
  obtain ⟨j, hjk, xs, hlen, hmem, hsum⟩ := h
  refine ⟨xs ++ List.replicate (k - j) 0, ?_, ?_, ?_⟩
  · simp only [List.length_append, hlen, List.length_replicate]
    omega
  · intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with hy | ⟨_, rfl⟩
    · exact hmem y hy
    · exact hzero
  · simp [hsum]
theorem exact_iff_shifted_atMost {A : Set G} {e : G} (he : e ∈ A)
    {k : ℕ} {x : G} :
    GroupRepExactly A k x ↔
      GroupRepAtMost (ShiftToZero A e) k (x - k • e) := by
  rw [groupRepExactly_shift_iff]
  constructor
  · intro hx
    exact ⟨k, le_rfl, hx⟩
  · intro hx
    exact groupRepExactly_of_atMost_of_zero hx (zero_mem_shiftToZero he)
theorem all_exact_iff_all_shifted_atMost {A : Set G} {e : G} (he : e ∈ A)
    (k : ℕ) :
    (∀ x : G, GroupRepExactly A k x) ↔
      (∀ y : G, GroupRepAtMost (ShiftToZero A e) k y) := by
  constructor
  · intro h y
    have := (exact_iff_shifted_atMost he (x := y + k • e)).mp (h (y + k • e))
    simpa using this
  · intro h x
    exact (exact_iff_shifted_atMost he).mpr (h (x - k • e))
end FiniteDictionary
end Erdos336
end

-- MODULE OrbitApproximation
section
namespace Erdos336
theorem exists_initial_orbit_net_and_return
    {K : Type*} [MetricSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ N : ℕ,
      L < N ∧
      dist (φ (N : ℤ)) 0 < ε ∧
      ∀ y : K, ∃ r : ℕ, r < N ∧ dist (φ (r : ℤ)) y < ε := by
  have hdenseNat : Dense (φ '' {z : ℤ | 0 ≤ z}) :=
    dense_image_int_tail φ hdense 0
  let V : ℕ → Set K := fun r => Metric.ball (φ (r : ℤ)) ε
  have hVopen : ∀ r : ℕ, IsOpen (V r) := fun r => Metric.isOpen_ball
  have hcover : (Set.univ : Set K) ⊆ ⋃ r : ℕ, V r := by
    intro y hy
    have hballOpen : IsOpen (Metric.ball y ε) := Metric.isOpen_ball
    have hballNe : (Metric.ball y ε).Nonempty :=
      ⟨y, Metric.mem_ball_self hε⟩
    obtain ⟨x, hximage, hxy⟩ :=
      hdenseNat.exists_mem_open hballOpen hballNe
    obtain ⟨z, hznonneg, rfl⟩ := hximage
    let r := z.toNat
    have hzr : (r : ℤ) = z := by
      dsimp [r]
      rw [Int.toNat_of_nonneg hznonneg]
    apply Set.mem_iUnion.mpr
    refine ⟨r, ?_⟩
    dsimp [V]
    rw [hzr]
    simpa [dist_comm] using hxy
  obtain ⟨T, hTcover⟩ :=
    CompactSpace.isCompact_univ.elim_finite_subcover V hVopen hcover
  let B : ℕ := max L (T.sum (fun x : ℕ => x) + 1)
  have hdenseTail : Dense (φ '' {z : ℤ | ((B + 1 : ℕ) : ℤ) ≤ z}) :=
    dense_image_int_tail φ hdense ((B + 1 : ℕ) : ℤ)
  have hzeroBallOpen : IsOpen (Metric.ball (0 : K) ε) := Metric.isOpen_ball
  have hzeroBallNe : (Metric.ball (0 : K) ε).Nonempty :=
    ⟨0, Metric.mem_ball_self hε⟩
  obtain ⟨x, hximage, hxball⟩ :=
    hdenseTail.exists_mem_open hzeroBallOpen hzeroBallNe
  obtain ⟨z, hzlarge, rfl⟩ := hximage
  have hznonneg : 0 ≤ z := by
    have hbase : (0 : ℤ) ≤ ((B + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    exact hbase.trans hzlarge
  let N := z.toNat
  have hNz : (N : ℤ) = z := by
    dsimp [N]
    rw [Int.toNat_of_nonneg hznonneg]
  refine ⟨N, ?_, ?_, ?_⟩
  · have hBL : L ≤ B := Nat.le_max_left _ _
    have hBN : B < N := by
      have hle : B + 1 ≤ N := by
        rw [← Int.ofNat_le]
        rw [hNz]
        exact hzlarge
      omega
    omega
  · rw [hNz]
    exact hxball
  · intro y
    have hymem : y ∈ (Set.univ : Set K) := Set.mem_univ y
    have hycover := hTcover hymem
    simp only [Set.mem_iUnion] at hycover
    obtain ⟨r, hrT, hry⟩ := hycover
    refine ⟨r, ?_, ?_⟩
    · have hrle : r ≤ T.sum (fun x : ℕ => x) :=
        Finset.single_le_sum_of_canonicallyOrdered
          (f := fun x : ℕ => x) hrT
      have hrB : r < B := by
        have : T.sum (fun x : ℕ => x) + 1 ≤ B := Nat.le_max_right _ _
        omega
      have hBN : B < N := by
        have hle : B + 1 ≤ N := by
          rw [← Int.ofNat_le]
          rw [hNz]
          exact hzlarge
        omega
      omega
    · simpa [V, dist_comm] using hry
end Erdos336
end

-- MODULE CyclicWrap
section
namespace Erdos336
private lemma sum_zmod_vals_le {N : ℕ} [NeZero N]
    (xs : List (ZMod N)) :
    (xs.map ZMod.val).sum ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx : x.val ≤ N := Nat.le_of_lt (ZMod.val_lt x)
      calc
        x.val + (xs.map ZMod.val).sum ≤ N + xs.length * N :=
          Nat.add_le_add hx ih
        _ = (Nat.succ xs.length) * N := by
          rw [Nat.succ_mul]
          omega
private lemma cast_sum_zmod_vals {N : ℕ} [NeZero N]
    (xs : List (ZMod N)) :
    (((xs.map ZMod.val).sum : ℕ) : ZMod N) = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [ZMod.natCast_zmod_val]
theorem exists_bounded_wrap_count
    {N : ℕ} [NeZero N] (r d : ZMod N) (xs : List (ZMod N))
    (heq : d + xs.sum = r) :
    ∃ t : ℕ, t ≤ xs.length ∧
      d.val + (xs.map ZMod.val).sum = r.val + t * N := by
  let S := d.val + (xs.map ZMod.val).sum
  have hcast : (S : ZMod N) = (r.val : ZMod N) := by
    dsimp [S]
    rw [Nat.cast_add]
    rw [cast_sum_zmod_vals, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact heq
  have hmod : S % N = r.val % N :=
    (ZMod.natCast_eq_natCast_iff' S r.val N).mp hcast
  have hrmod : r.val % N = r.val := Nat.mod_eq_of_lt (ZMod.val_lt r)
  have hSbound : S < (xs.length + 1) * N := by
    dsimp [S]
    have hd := ZMod.val_lt d
    have hs := sum_zmod_vals_le xs
    nlinarith
  let t := S / N
  have ht : t ≤ xs.length := by
    dsimp [t]
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hN).2 (by simpa [Nat.add_comm] using hSbound)
  refine ⟨t, ht, ?_⟩
  have hdiv := (Nat.mod_add_div S N).symm
  rw [hmod, hrmod] at hdiv
  dsimp [t]
  calc
    S = r.val + N * (S / N) := hdiv
    _ = r.val + (S / N) * N := by ring
end Erdos336
end

-- MODULE CyclicWrapNorm
section
namespace Erdos336
private lemma map_sum_zmod_vals
    {K : Type*} [AddCommGroup K] (φ : ℤ →+ K)
    {N : ℕ} (xs : List (ZMod N)) :
    (xs.map (fun a => φ (a.val : ℤ))).sum =
      φ ((xs.map ZMod.val).sum : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add, map_add]
theorem norm_cyclic_wrap_error
    {K : Type*} [SeminormedAddCommGroup K] (φ : ℤ →+ K)
    {N : ℕ} [NeZero N] (r d : ZMod N) (xs : List (ZMod N))
    (heq : d + xs.sum = r) :
    ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
        φ (r.val : ℤ)‖ ≤ (xs.length : ℝ) * ‖φ (N : ℤ)‖ := by
  obtain ⟨t, ht, hwrap⟩ := exists_bounded_wrap_count r d xs heq
  have hφ :
      φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum =
        φ (r.val : ℤ) + t • φ (N : ℤ) := by
    rw [map_sum_zmod_vals]
    have hwrapZ :
        (d.val : ℤ) + ((xs.map ZMod.val).sum : ℤ) =
          (r.val : ℤ) + (t : ℤ) * (N : ℤ) := by exact_mod_cast hwrap
    rw [← map_add, hwrapZ, map_add]
    congr 1
    simpa [nsmul_eq_mul] using (AddMonoidHom.map_nsmul φ t (N : ℤ))
  rw [hφ]
  simp only [add_sub_cancel_left]
  calc
    ‖t • φ (N : ℤ)‖ ≤ (t : ℝ) * ‖φ (N : ℤ)‖ := norm_nsmul_le
    _ ≤ (xs.length : ℝ) * ‖φ (N : ℤ)‖ := by
      gcongr
end Erdos336
end

-- MODULE CyclicApproximationHelpers
section
namespace Erdos336
def CyclicApproxSet
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) (N : ℕ) (E : Set K) (δ : ℝ) : Set (ZMod N) :=
  {a | ∃ e ∈ E, ‖φ (a.val : ℤ) - e‖ < δ}
private lemma approximate_list
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {F : Set K} {A : Set (ZMod N)} {η : ℝ}
    (_hη : 0 ≤ η)
    (happrox : ∀ y ∈ F, ∃ a ∈ A, ‖φ (a.val : ℤ) - y‖ ≤ η)
    (ys : List K) (hys : ∀ y ∈ ys, y ∈ F) :
    ∃ xs : List (ZMod N),
      xs.length = ys.length ∧
      (∀ a ∈ xs, a ∈ A) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - ys.sum‖ ≤
        (ys.length : ℝ) * η := by
  induction ys with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons y ys ih =>
      obtain ⟨a, haA, hay⟩ := happrox y (hys y (by simp))
      have htail : ∀ z ∈ ys, z ∈ F := by
        intro z hz
        exact hys z (by simp [hz])
      obtain ⟨xs, hlen, hxmem, hxerr⟩ := ih htail
      refine ⟨a :: xs, by simp [hlen], ?_, ?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact haA
        · exact hxmem z hz
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hrearrange :
            φ (a.val : ℤ) + (xs.map (fun z => φ (z.val : ℤ))).sum -
                (y + ys.sum) =
              (φ (a.val : ℤ) - y) +
                ((xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum) := by abel
        rw [hrearrange]
        calc
          ‖(φ (a.val : ℤ) - y) +
              ((xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum)‖ ≤
              ‖φ (a.val : ℤ) - y‖ +
                ‖(xs.map (fun z => φ (z.val : ℤ))).sum - ys.sum‖ :=
            norm_add_le _ _
          _ ≤ η + (ys.length : ℝ) * η := add_le_add hay hxerr
          _ = (Nat.succ ys.length : ℝ) * η := by
            push_cast
            ring
theorem approximate_group_rep_by_residues
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {F : Set K} {A : Set (ZMod N)}
    {η : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ y ∈ F, ∃ a ∈ A, ‖φ (a.val : ℤ) - y‖ ≤ η)
    {l : ℕ} {y : K} (hrep : GroupRepExactly F l y) :
    ∃ xs : List (ZMod N),
      xs.length = l ∧
      (∀ a ∈ xs, a ∈ A) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - y‖ ≤ (l : ℝ) * η := by
  obtain ⟨ys, hlen, hymem, hysum⟩ := hrep
  obtain ⟨xs, hxslen, hxmem, hxerr⟩ :=
    approximate_list φ hη happrox ys hymem
  refine ⟨xs, by simpa [hlen] using hxslen, hxmem, ?_⟩
  simpa [hlen, hysum] using hxerr
theorem approximate_residue_rep_by_group
    {K : Type*} [SeminormedAddCommGroup K]
    (φ : ℤ →+ K) {N : ℕ} {A : Set (ZMod N)} {E : Set K}
    {η : ℝ} (_hη : 0 ≤ η)
    (happrox : ∀ a ∈ A, ∃ e ∈ E, ‖φ (a.val : ℤ) - e‖ ≤ η)
    {l : ℕ} {r : ZMod N} (hrep : GroupRepExactly A l r) :
    ∃ xs : List (ZMod N), ∃ es : List K,
      xs.length = l ∧
      (∀ a ∈ xs, a ∈ A) ∧
      xs.sum = r ∧
      es.length = l ∧
      (∀ e ∈ es, e ∈ E) ∧
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ ≤
        (l : ℝ) * η := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hrep
  have hrecursive : ∀ (xs : List (ZMod N)),
      (∀ a ∈ xs, a ∈ A) →
      ∃ es : List K,
        es.length = xs.length ∧
        (∀ e ∈ es, e ∈ E) ∧
        ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ ≤
          (xs.length : ℝ) * η := by
    intro zs hzmem
    induction zs with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons a zs ih =>
        obtain ⟨e, heE, hae⟩ := happrox a (hzmem a (by simp))
        have htail : ∀ z ∈ zs, z ∈ A := by
          intro z hz
          exact hzmem z (by simp [hz])
        obtain ⟨es, hlen', hemem, herr⟩ := ih htail
        refine ⟨e :: es, by simp [hlen'], ?_, ?_⟩
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact heE
          · exact hemem z hz
        · simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hrearrange :
              φ (a.val : ℤ) + (zs.map (fun z => φ (z.val : ℤ))).sum -
                  (e + es.sum) =
                (φ (a.val : ℤ) - e) +
                  ((zs.map (fun z => φ (z.val : ℤ))).sum - es.sum) := by abel
          rw [hrearrange]
          calc
            ‖(φ (a.val : ℤ) - e) +
                ((zs.map (fun z => φ (z.val : ℤ))).sum - es.sum)‖ ≤
                ‖φ (a.val : ℤ) - e‖ +
                  ‖(zs.map (fun z => φ (z.val : ℤ))).sum - es.sum‖ :=
              norm_add_le _ _
            _ ≤ η + (zs.length : ℝ) * η := add_le_add hae herr
            _ = (Nat.succ zs.length : ℝ) * η := by push_cast; ring
  obtain ⟨es, heslen, hemem, herr⟩ := hrecursive xs hxmem
  refine ⟨xs, es, hlen, hxmem, hxsum, by simpa [hlen] using heslen,
    hemem, ?_⟩
  simpa [hlen] using herr
end Erdos336
end

-- MODULE CyclicCompactApproximation
section
namespace Erdos336
open scoped Pointwise
def CyclicRemovalBound (h M : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (A : Set (ZMod N)) (x : ZMod N),
    0 ∈ A →
    (∀ y : ZMod N, GroupRepExactly (A ∪ {x}) h y) →
    (∃ q : ℕ, ∀ y : ZMod N, GroupRepExactly A q y) →
    ∀ y : ZMod N, GroupRepExactly A M y
private lemma compact_nsmul'
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] {E : Set K} (hE : IsCompact E) :
    ∀ M : ℕ, IsCompact (M • E) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih => rw [succ_nsmul]; exact ih.add hE
private lemma groupRep_of_mem_nsmul
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : y ∈ M • E) : GroupRepExactly E M y := by
  rw [Set.mem_nsmul] at hy
  obtain ⟨f, hf⟩ := hy
  let xs : List K := List.ofFn (fun i : Fin M => (f i : K))
  exact ⟨xs, by simp [xs], by
    intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2, hf⟩
private lemma mem_nsmul_of_groupRep
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : GroupRepExactly E M y) : y ∈ M • E := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hy
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → E := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = y
  rw [List.ofFn_get]
  exact hxsum
theorem compact_removal_of_cyclic_bound
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {E : Set K} {x : K} {h q M : ℕ}
    (hEclosed : IsClosed E) (hzero : 0 ∈ E)
    (hparent : ∀ y : K, GroupRepExactly (E ∪ {x}) h y)
    (hexact : ∀ y : K, GroupRepExactly E q y)
    (hcyclic : CyclicRemovalBound (h + 1) M) :
    ∀ y : K, GroupRepExactly E M y := by
  intro y
  have hEcompact : IsCompact E := hEclosed.isCompact
  have hpowerCompact : IsCompact (M • E) := compact_nsmul' hEcompact M
  have hpowerClosed : IsClosed (M • E) := hpowerCompact.isClosed
  apply groupRep_of_mem_nsmul
  rw [Metric.mem_of_closed' hpowerClosed]
  intro ε hε
  let C : ℕ := h + q + M + 1
  let δ : ℝ := ε / (8 * ((C : ℝ) + 1))
  let η : ℝ := δ / (8 * ((C : ℝ) + 1))
  have hCpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hηδ : η < δ := by
    dsimp [η]
    have : (1 : ℝ) < 8 * ((C : ℝ) + 1) := by nlinarith [hCpos]
    exact div_lt_self hδpos this
  obtain ⟨N, hNpos, hreturn, hnet⟩ :=
    exists_initial_orbit_net_and_return φ hdense hηpos 0
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hreturnNorm : ‖φ (N : ℤ)‖ < η := by
    simpa [dist_eq_norm] using hreturn
  have hnetNorm : ∀ z : K, ∃ r : ℕ, r < N ∧ ‖φ (r : ℤ) - z‖ < η := by
    intro z
    obtain ⟨r, hrN, hrz⟩ := hnet z
    exact ⟨r, hrN, by simpa [dist_eq_norm] using hrz⟩
  let A : Set (ZMod N) := CyclicApproxSet φ N E δ
  obtain ⟨rx, hrxN, hrx⟩ := hnetNorm x
  let zx : ZMod N := (rx : ZMod N)
  have hzxval : zx.val = rx := by
    dsimp [zx]
    exact ZMod.val_natCast_of_lt hrxN
  have happroxE : ∀ z ∈ E, ∃ a ∈ A, ‖φ (a.val : ℤ) - z‖ ≤ η := by
    intro z hzE
    obtain ⟨r, hrN, hrz⟩ := hnetNorm z
    let a : ZMod N := (r : ZMod N)
    have haval : a.val = r := ZMod.val_natCast_of_lt hrN
    refine ⟨a, ?_, le_of_lt ?_⟩
    · exact ⟨z, hzE, by rw [haval]; exact hrz.trans hηδ⟩
    · rw [haval]
      exact hrz
  have happroxParent : ∀ z ∈ E ∪ {x},
      ∃ a ∈ A ∪ {zx}, ‖φ (a.val : ℤ) - z‖ ≤ η := by
    intro z hz
    rcases hz with hzE | rfl
    · obtain ⟨a, haA, haerr⟩ := happroxE z hzE
      exact ⟨a, Or.inl haA, haerr⟩
    · refine ⟨zx, Or.inr rfl, le_of_lt ?_⟩
      rw [hzxval]
      exact hrx
  have hzeroA : (0 : ZMod N) ∈ A := by
    refine ⟨0, hzero, ?_⟩
    simp [hδpos]
  have hsmall (l : ℕ) (hl : l ≤ C) :
      (l : ℝ) * η + (l : ℝ) * η < δ := by
    dsimp [η]
    have hlR : (l : ℝ) ≤ C := by exact_mod_cast hl
    have hden : (0 : ℝ) < 8 * ((C : ℝ) + 1) := by positivity
    have hratio : 2 * (l : ℝ) / (8 * ((C : ℝ) + 1)) < 1 := by
      apply (div_lt_one hden).2
      nlinarith [hCpos]
    calc
      (l : ℝ) * (δ / (8 * ((C : ℝ) + 1))) +
          (l : ℝ) * (δ / (8 * ((C : ℝ) + 1))) =
        δ * (2 * (l : ℝ) / (8 * ((C : ℝ) + 1))) := by ring
      _ < δ * 1 := (mul_lt_mul_of_pos_left hratio hδpos)
      _ = δ := mul_one δ
  have discrepancy_mem (l : ℕ) (hl : l ≤ C)
      (r : ZMod N) (xs : List (ZMod N)) (hlen : xs.length = l)
      (herr : ‖(xs.map (fun a => φ (a.val : ℤ))).sum -
          φ (r.val : ℤ)‖ ≤ (l : ℝ) * η) :
      r - xs.sum ∈ A := by
    let d := r - xs.sum
    have heq : d + xs.sum = r := by dsimp [d]; abel
    have hwrap := norm_cyclic_wrap_error φ r d xs heq
    rw [hlen] at hwrap
    have hretle : ‖φ (N : ℤ)‖ ≤ η := le_of_lt hreturnNorm
    have hwrap' :
        ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
            φ (r.val : ℤ)‖ ≤ (l : ℝ) * η :=
      hwrap.trans (mul_le_mul_of_nonneg_left hretle (by positivity))
    refine ⟨0, hzero, ?_⟩
    have hrearrange :
        φ (d.val : ℤ) =
          (φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)) -
            ((xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ)) := by abel
    rw [sub_zero, hrearrange]
    calc
      ‖(φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)) -
            ((xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ))‖ ≤
          ‖φ (d.val : ℤ) + (xs.map (fun a => φ (a.val : ℤ))).sum -
              φ (r.val : ℤ)‖ +
            ‖(xs.map (fun a => φ (a.val : ℤ))).sum - φ (r.val : ℤ)‖ :=
        norm_sub_le _ _
      _ ≤ (l : ℝ) * η + (l : ℝ) * η := add_le_add hwrap' herr
      _ < δ := hsmall l hl
  have hparentFinite : ∀ r : ZMod N,
      GroupRepExactly (A ∪ {zx}) (h + 1) r := by
    intro r
    obtain ⟨xs, hlen, hxmem, hxerr⟩ :=
      approximate_group_rep_by_residues φ (le_of_lt hηpos)
        happroxParent (hparent (φ (r.val : ℤ)))
    let d := r - xs.sum
    have hdA : d ∈ A := by
      apply discrepancy_mem h (by dsimp [C]; omega) r xs hlen
      exact hxerr
    refine ⟨d :: xs, by simp [hlen], ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact Or.inl hdA
      · exact hxmem a ha
    · simp [d]
  have hexactFinite : ∀ r : ZMod N,
      GroupRepExactly A (q + 1) r := by
    intro r
    obtain ⟨xs, hlen, hxmem, hxerr⟩ :=
      approximate_group_rep_by_residues φ (le_of_lt hηpos)
        happroxE (hexact (φ (r.val : ℤ)))
    let d := r - xs.sum
    have hdA : d ∈ A := by
      apply discrepancy_mem q (by dsimp [C]; omega) r xs hlen
      exact hxerr
    refine ⟨d :: xs, by simp [hlen], ?_, by simp [d]⟩
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hdA
    · exact hxmem a ha
  have hfinite := hcyclic N hNpos A zx hzeroA hparentFinite
    ⟨q + 1, hexactFinite⟩
  obtain ⟨ry, hryN, hry⟩ := hnetNorm y
  let rtarget : ZMod N := (ry : ZMod N)
  have hryval : rtarget.val = ry := by
    dsimp [rtarget]
    exact ZMod.val_natCast_of_lt hryN
  obtain ⟨xs, es, hxslen, hxmem, hxsum, heslen, hemem, hxeerr⟩ :=
    approximate_residue_rep_by_group φ (le_of_lt hδpos)
      (fun a ha => by
        obtain ⟨e, heE, hae⟩ := ha
        exact ⟨e, heE, le_of_lt hae⟩)
      (hfinite rtarget)
  have hwrapFinal := norm_cyclic_wrap_error φ rtarget 0 xs (by simpa using hxsum)
  rw [hxslen] at hwrapFinal
  have hwrapFinal' :
      ‖(xs.map (fun a => φ (a.val : ℤ))).sum - φ (rtarget.val : ℤ)‖ ≤
        (M : ℝ) * η := by
    simpa using hwrapFinal.trans
      (mul_le_mul_of_nonneg_left (le_of_lt hreturnNorm) (by positivity))
  have hzmem : es.sum ∈ M • E := by
    apply mem_nsmul_of_groupRep
    exact ⟨es, heslen, hemem, rfl⟩
  refine ⟨es.sum, hzmem, ?_⟩
  rw [dist_eq_norm]
  have hry' : ‖φ (rtarget.val : ℤ) - y‖ < η := by
    rw [hryval]
    exact hry
  have hbound :
      ‖y - es.sum‖ ≤ η + (M : ℝ) * η + (M : ℝ) * δ := by
    have h1 : ‖y - φ (rtarget.val : ℤ)‖ ≤ η := by
      rw [norm_sub_rev]
      exact le_of_lt hry'
    have h2 :
        ‖φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum‖ ≤ (M : ℝ) * η := by
      rw [norm_sub_rev]
      exact hwrapFinal'
    have hrearrange :
        y - es.sum =
          (y - φ (rtarget.val : ℤ)) +
          (φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum) +
          ((xs.map (fun a => φ (a.val : ℤ))).sum - es.sum) := by abel
    rw [hrearrange]
    calc
      ‖(y - φ (rtarget.val : ℤ)) +
          (φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum) +
          ((xs.map (fun a => φ (a.val : ℤ))).sum - es.sum)‖ ≤
        ‖y - φ (rtarget.val : ℤ)‖ +
          ‖φ (rtarget.val : ℤ) -
            (xs.map (fun a => φ (a.val : ℤ))).sum‖ +
          ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ := by
            calc
              _ ≤ ‖(y - φ (rtarget.val : ℤ)) +
                    (φ (rtarget.val : ℤ) -
                      (xs.map (fun a => φ (a.val : ℤ))).sum)‖ +
                    ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ :=
                norm_add_le _ _
              _ ≤ (‖y - φ (rtarget.val : ℤ)‖ +
                    ‖φ (rtarget.val : ℤ) -
                      (xs.map (fun a => φ (a.val : ℤ))).sum‖) +
                    ‖(xs.map (fun a => φ (a.val : ℤ))).sum - es.sum‖ := by
                gcongr
                exact norm_add_le _ _
      _ ≤ η + (M : ℝ) * η + (M : ℝ) * δ := by
        exact add_le_add (add_le_add h1 h2) hxeerr
  apply lt_of_le_of_lt hbound
  dsimp [η, δ]
  have hMCnat : M ≤ C := by dsimp [C]; omega
  have hMC : (M : ℝ) ≤ (C : ℝ) := by exact_mod_cast hMCnat
  have hden : (0 : ℝ) < 8 * ((C : ℝ) + 1) := by positivity
  field_simp
  nlinarith [hMC, hCpos]
end Erdos336
end

-- MODULE CompactCover
section
namespace Erdos336
theorem finite_representable_patch_cover
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ} {U : Set K}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hdense : Dense (φ '' {s : ℤ | ZRepExactly D M s})) :
    ∃ S : Finset ℤ,
      (∀ s ∈ S, ZRepExactly D M s) ∧
      (∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) := by
  let R := {s : ℤ | ZRepExactly D M s}
  let V : R → Set K := fun s => {y | y - φ s.1 ∈ U}
  have hVopen : ∀ s : R, IsOpen (V s) := by
    intro s
    exact hUopen.preimage (continuous_sub_right (φ s.1))
  have hcoverK : (Set.univ : Set K) ⊆ ⋃ s : R, V s := by
    intro y hy
    let W : Set K := {x | y - x ∈ U}
    have hWopen : IsOpen W := by
      exact hUopen.preimage (continuous_const.sub continuous_id)
    have hWne : W.Nonempty := by
      obtain ⟨u, hu⟩ := hUne
      exact ⟨y - u, by simpa [W]⟩
    obtain ⟨x, hximage, hxW⟩ := hdense.exists_mem_open hWopen hWne
    obtain ⟨s, hsR, rfl⟩ := hximage
    apply Set.mem_iUnion.mpr
    refine ⟨⟨s, hsR⟩, ?_⟩
    exact hxW
  obtain ⟨T, hTcover⟩ :=
    CompactSpace.isCompact_univ.elim_finite_subcover V hVopen hcoverK
  let S : Finset ℤ := T.image (fun s : R => s.1)
  refine ⟨S, ?_, ?_⟩
  · intro s hs
    simp only [S, Finset.mem_image] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact t.2
  · intro n
    have hnmem : φ n ∈ (Set.univ : Set K) := Set.mem_univ _
    have hnsub := hTcover hnmem
    simp only [Set.mem_iUnion] at hnsub
    obtain ⟨t, htT, htV⟩ := hnsub
    refine ⟨t.1, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨t, htT, rfl⟩
    · change φ n - φ t.1 ∈ U at htV
      simpa using htV
end Erdos336
end

-- MODULE DenseExactPower
section
namespace Erdos336
open scoped Pointwise
private theorem nsmul_topological_closure_subset
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] (A : Set K) :
    ∀ M : ℕ, M • closure A ⊆ closure (M • A) := by
  intro M
  induction M with
  | zero => exact subset_closure
  | succ M ih =>
      rw [succ_nsmul]
      intro y hy
      obtain ⟨x, hx, z, hz, rfl⟩ := hy
      have hx' : x ∈ closure (M • A) := ih hx
      exact vadd_set_closure_subset (M • A) A ⟨x, hx', z, hz, rfl⟩
private theorem zRep_of_mem_nsmul
    {D : Set ℤ} {M : ℕ} {s : ℤ} (hs : s ∈ M • D) :
    ZRepExactly D M s := by
  rw [Set.mem_nsmul] at hs
  obtain ⟨f, hf⟩ := hs
  let xs : List ℤ := List.ofFn (fun i : Fin M => (f i : ℤ))
  refine ⟨xs, by simp [xs], ?_, ?_⟩
  · intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2
  · exact hf
theorem dense_representable_of_closed_power_cover
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ}
    (hcover : M • closure (φ '' D) = (Set.univ : Set K)) :
    Dense (φ '' {s : ℤ | ZRepExactly D M s}) := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  intro y hy
  have hyclosed : y ∈ closure (M • (φ '' D)) := by
    apply nsmul_topological_closure_subset (φ '' D) M
    rw [hcover]
    exact Set.mem_univ y
  apply closure_mono ?_ hyclosed
  intro z hz
  rw [← Set.image_nsmul φ D M] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  exact ⟨s, zRep_of_mem_nsmul hs, rfl⟩
theorem finite_patch_cover_of_closed_power
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K) {D : Set ℤ} {M : ℕ} {U : Set K}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hpower : M • closure (φ '' D) = (Set.univ : Set K)) :
    ∃ S : Finset ℤ,
      (∀ s ∈ S, ZRepExactly D M s) ∧
      (∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U) := by
  apply finite_representable_patch_cover φ hUopen hUne
  exact dense_representable_of_closed_power_cover φ hpower
end Erdos336
end

-- MODULE MasterTransference
section
namespace Erdos336
open PiecewiseBohrTransfer
private lemma rep_iff_zRep {D : Set ℤ} {k : ℕ} {n : ℤ} :
    Rep D k n ↔ ZRepExactly D k n := Iff.rfl
theorem eventuallyExactlyZ_of_piecewise_patch
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P D : Set ℤ}
    {S : Finset ℤ} {c : ℤ} {h M : ℕ}
    (hzero : 0 ∈ D)
    (hparent : EventuallyWithOneExtra D c h)
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U)
    (hPrep : ∀ p ∈ P, ZRepExactly D (2 * h) p)
    (hSrep : ∀ s ∈ S, ZRepExactly D M s) :
    EventuallyExactlyZ D (M + 3 * h) := by
  have hthickRep : RepThick D (2 * h + M) := by
    apply repThick_of_patch_cover hT hpatch hcover
    · intro p hp
      exact (rep_iff_zRep).mpr (hPrep p hp)
    · intro s hs
      exact (rep_iff_zRep).mpr (hSrep s hs)
  have hthick : ExactPowerThick D (2 * h + M) := by
    intro F
    obtain ⟨a, ha⟩ := hthickRep F
    exact ⟨a, fun x hx => (rep_iff_zRep).mp (ha x hx)⟩
  have hout := eventuallyExactlyZ_of_thick_of_oneExtra hzero hthick hparent
  convert hout using 1; omega
end Erdos336
end

-- MODULE GeneralPatchTransference
section
namespace Erdos336
open scoped Pointwise
open PiecewiseBohrTransfer
private lemma groupRep_of_mem_nsmul_general
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : y ∈ M • E) : GroupRepExactly E M y := by
  rw [Set.mem_nsmul] at hy
  obtain ⟨f, hf⟩ := hy
  let xs : List K := List.ofFn (fun i : Fin M => (f i : K))
  exact ⟨xs, by simp [xs], by
    intro z hz
    simp only [xs, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (f i).2, hf⟩
private lemma mem_nsmul_of_groupRep_general
    {K : Type*} [AddCommGroup K] {E : Set K} {M : ℕ} {y : K}
    (hy : GroupRepExactly E M y) : y ∈ M • E := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hy
  subst M
  rw [Set.mem_nsmul]
  let f : Fin xs.length → E := fun i =>
    ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
  refine ⟨f, ?_⟩
  change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = y
  rw [List.ofFn_get]
  exact hxsum
theorem eventuallyExactlyZ_of_general_piecewise_patch
    {K : Type*} {φ : ℤ → K} {U : Set K} {T P D : Set ℤ}
    {S : Finset ℤ} {c : ℤ} {h M R : ℕ}
    (hzero : 0 ∈ D)
    (hparent : EventuallyWithOneExtra D c h)
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hcover : ∀ n : ℤ, ∃ s ∈ S, φ (n - s) ∈ U)
    (hPrep : ∀ p ∈ P, ZRepExactly D R p)
    (hSrep : ∀ s ∈ S, ZRepExactly D M s) :
    EventuallyExactlyZ D (M + R + h) := by
  have hthickRep : RepThick D (R + M) := by
    apply repThick_of_patch_cover hT hpatch hcover
    · exact hPrep
    · exact hSrep
  have hthick : ExactPowerThick D (R + M) := hthickRep
  have hout := eventuallyExactlyZ_of_thick_of_oneExtra hzero hthick hparent
  convert hout using 1; omega
theorem eventuallyExactlyZ_of_compact_power_and_general_patch
    {K : Type*} [TopologicalSpace K] [AddCommGroup K]
    [IsTopologicalAddGroup K] [CompactSpace K]
    (φ : ℤ →+ K)
    {U : Set K} {T P D : Set ℤ} {c : ℤ} {h M R : ℕ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hzero : 0 ∈ D)
    (hparent : EventuallyWithOneExtra D c h)
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hPrep : ∀ p ∈ P, ZRepExactly D R p)
    (hpower : M • closure (φ '' D) = (Set.univ : Set K)) :
    EventuallyExactlyZ D (M + R + h) := by
  obtain ⟨S, hSrep, hcover⟩ :=
    finite_patch_cover_of_closed_power φ hUopen hUne hpower
  exact eventuallyExactlyZ_of_general_piecewise_patch hzero hparent hT
    hpatch hcover hPrep hSrep
theorem eventuallyExactlyZ_of_cyclic_bound_and_general_patch
    {K : Type*} [NormedAddCommGroup K] [CompactSpace K]
    (φ : ℤ →+ K) (hdense : DenseRange φ)
    {U : Set K} {T P D : Set ℤ} {c : ℤ} {h q M R : ℕ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hzero : 0 ∈ D)
    (hparent : EventuallyWithOneExtra D c h)
    (hexact : EventuallyExactlyZ D q)
    (hT : ThickZ T)
    (hpatch : ∀ n : ℤ, φ n ∈ U → n ∈ T → n ∈ P)
    (hPrep : ∀ p ∈ P, ZRepExactly D R p)
    (hcyclic : CyclicRemovalBound (h + 1) M) :
    EventuallyExactlyZ D (M + R + h) := by
  let E : Set K := closure (φ '' D)
  have hEclosed : IsClosed E := isClosed_closure
  have hzeroE : 0 ∈ E := by
    apply subset_closure
    exact ⟨0, hzero, by simp⟩
  have hparentPower : h • (E ∪ {φ c}) = (Set.univ : Set K) :=
    closed_parent_power_eq_univ_of_eventuallyWithOneExtra φ hdense hparent
  have hexactPower : q • E = (Set.univ : Set K) :=
    closed_power_eq_univ_of_eventuallyExactlyZ φ hdense hexact
  have hparentRep : ∀ y : K, GroupRepExactly (E ∪ {φ c}) h y := by
    intro y
    apply groupRep_of_mem_nsmul_general
    rw [hparentPower]
    exact Set.mem_univ y
  have hexactRep : ∀ y : K, GroupRepExactly E q y := by
    intro y
    apply groupRep_of_mem_nsmul_general
    rw [hexactPower]
    exact Set.mem_univ y
  have hMrep : ∀ y : K, GroupRepExactly E M y :=
    compact_removal_of_cyclic_bound φ hdense hEclosed hzeroE
      hparentRep hexactRep hcyclic
  have hMpower : M • E = (Set.univ : Set K) := by
    apply Set.eq_univ_of_forall
    intro y
    exact mem_nsmul_of_groupRep_general (hMrep y)
  exact eventuallyExactlyZ_of_compact_power_and_general_patch φ hUopen hUne
    hzero hparent hT hpatch hPrep hMpower
end Erdos336
end

-- MODULE AutomaticBohrPatch
section
namespace Erdos336
open PiecewiseBohrTransfer
theorem eventuallyExactlyZ_of_cyclic_bound_auto_patch
    {D : Set ℤ} {c : ℤ} {h q M : ℕ}
    (hzero : 0 ∈ D)
    (hparent : EventuallyWithOneExtra D c h)
    (hexact : EventuallyExactlyZ D q)
    (hcyclic : CyclicRemovalBound (h + 1) M) :
    EventuallyExactlyZ D (M + 4 * h + h) := by
  classical
  have hsynd := exactPowerEventuallySyndetic_of_oneExtra hzero hparent
  let s : ℕ := h + 1
  let qB : ℕ := 4 * s ^ 2
  let d : ℕ := 16 * qB ^ 3
  have hdata : ∀ R : ℕ,
      ∃ θ : Fin d → AddCircle (1 : ℝ), ∃ center : ℤ,
      ∀ x : ℤ, x.natAbs ≤ R →
        (∀ j : Fin d,
          ‖((AddCircle.toCircle (x • θ j) : Circle) : ℂ) - 1‖ ≤
            (1 / 2 : ℝ)) →
        ZRepExactly D (4 * h) (center + x) := by
    simpa [s, qB, d] using
      exists_local_bohr_data_of_exactPowerEventuallySyndetic hsynd
  choose θseq center hθseq using hdata
  let G := Fin d → AddCircle (1 : ℝ)
  obtain ⟨θ, σ, hσmono, hσlim⟩ :=
    CompactSpace.tendsto_subseq (fun R : ℕ => θseq R)
  let ψ : ℤ →+ G := zmultiplesHom G θ
  let phaseNorm : G → Fin d → ℝ := fun a j =>
    ‖((AddCircle.toCircle (a j) : Circle) : ℂ) - 1‖
  let U : Set G := {a | ∀ j, phaseNorm a j < (1 / 4 : ℝ)}
  have hphase_cont (x : ℤ) (j : Fin d) :
      Continuous (fun a : G => phaseNorm (x • a) j) := by
    have hcoord : Continuous (fun a : G => x • a j) :=
      (continuous_apply j).zsmul x
    have hcircle : Continuous (fun a : G =>
        ((AddCircle.toCircle (x • a j) : Circle) : ℂ)) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hcoord)
    exact (hcircle.sub continuous_const).norm
  have hUopen : IsOpen U := by
    dsimp [U]
    rw [show {a : G | ∀ j, phaseNorm a j < (1 / 4 : ℝ)} =
        ⋂ j : Fin d, {a : G | phaseNorm a j < (1 / 4 : ℝ)} by
      ext a
      simp]
    apply isOpen_iInter_of_finite
    intro j
    have hcoord : Continuous (fun a : G =>
        ((AddCircle.toCircle (a j) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply j))
    exact isOpen_lt ((hcoord.sub continuous_const).norm) continuous_const
  have hUzero : (0 : G) ∈ U := by
    intro j
    change ‖((AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : Circle) : ℂ) - 1‖ <
      (1 / 4 : ℝ)
    rw [AddCircle.toCircle_zero]
    norm_num
  have hlocal : ∀ R : ℕ, ∃ z : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → ψ x ∈ U → x + z ∈ {n | ZRepExactly D (4 * h) n} := by
    intro R
    let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ∀ x ∈ I, ψ x ∈ U →
          ∀ j : Fin d,
            phaseNorm (x • θseq (σ n)) j < (1 / 2 : ℝ) := by
      rw [Finset.eventually_all]
      intro x hxI
      by_cases hxU : ψ x ∈ U
      · have hall : ∀ᶠ n : ℕ in Filter.atTop,
            ∀ j : Fin d,
              phaseNorm (x • θseq (σ n)) j < (1 / 2 : ℝ) := by
          rw [Filter.eventually_all]
          intro j
          have hlim : Filter.Tendsto
              (fun n : ℕ => phaseNorm (x • θseq (σ n)) j)
              Filter.atTop
              (nhds (phaseNorm (x • θ) j)) := by
            exact ((hphase_cont x j).tendsto θ).comp hσlim
          have hquarter : phaseNorm (x • θ) j < (1 / 4 : ℝ) := by
            have := hxU j
            simpa [ψ, zmultiplesHom_apply] using this
          exact hlim.eventually_lt_const (by linarith)
        filter_upwards [hall] with n hn
        intro _
        simpa [phaseNorm, Pi.smul_apply] using hn
      · exact Filter.Eventually.of_forall fun n h => (hxU h).elim
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 hev)
    let n : ℕ := max N R
    have hnN : N ≤ n := le_max_left _ _
    have hRn : R ≤ n := le_max_right _ _
    have hnσ : n ≤ σ n := hσmono.le_apply
    have hRσ : R ≤ σ n := le_trans hRn hnσ
    refine ⟨center (σ n), ?_⟩
    intro x hxR hxU
    have hxabs : |x| ≤ (R : ℤ) := by
      calc
        |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
        _ ≤ (R : ℤ) := by exact_mod_cast hxR
    have hxI : x ∈ I := by
      rw [Finset.mem_Icc]
      exact (abs_le.mp hxabs)
    have happ := hN n hnN x hxI hxU
    have hphase : ∀ j : Fin d,
        ‖((AddCircle.toCircle (x • θseq (σ n) j) : Circle) : ℂ) - 1‖ ≤
          (1 / 2 : ℝ) := by
      intro j
      have := happ j
      dsimp [phaseNorm] at this
      exact le_of_lt (by simpa [Pi.smul_apply] using this)
    have hrep := hθseq (σ n) x (le_trans hxR hRσ) hphase
    simpa [add_comm] using hrep
  let Rψ : AddSubgroup G := ψ.range
  let H : AddSubgroup G := Rψ.topologicalClosure
  have hRH : Rψ ≤ H := AddSubgroup.le_topologicalClosure Rψ
  let φ : ℤ →+ H := (AddSubgroup.inclusion hRH).comp ψ.rangeRestrict
  let : CompactSpace H :=
    isCompact_iff_compactSpace.mp
      (AddSubgroup.isClosed_topologicalClosure Rψ).isCompact
  have hφdense : DenseRange φ := by
    have hincl : DenseRange (Set.inclusion (show (Rψ : Set G) ⊆ (H : Set G) from hRH)) := by
      apply (denseRange_inclusion_iff hRH).2
      intro y hy
      simpa [H, AddSubgroup.topologicalClosure_coe] using hy
    have hrange : DenseRange ψ.rangeRestrict :=
      (AddMonoidHom.rangeRestrict_surjective ψ).denseRange
    have hcomp := hincl.comp hrange (continuous_inclusion hRH)
    have hfun : (φ : ℤ → H) =
        Set.inclusion (show (Rψ : Set G) ⊆ (H : Set G) from hRH) ∘
          ψ.rangeRestrict := by rfl
    rw [hfun]
    exact hcomp
  let UH : Set H := {y | (y : G) ∈ U}
  have hUHopen : IsOpen UH := by
    exact hUopen.preimage continuous_subtype_val
  have hUHne : UH.Nonempty := by
    exact ⟨0, hUzero⟩
  have hlocalH : ∀ R : ℕ, ∃ z : ℤ, ∀ x : ℤ,
      x.natAbs ≤ R → φ x ∈ UH →
        x + z ∈ {n | ZRepExactly D (4 * h) n} := by
    intro R
    obtain ⟨z, hz⟩ := hlocal R
    refine ⟨z, ?_⟩
    intro x hx hxU
    apply hz x hx
    have hval : ((φ x : H) : G) = ψ x := by rfl
    simpa [UH, hval] using hxU
  obtain ⟨W, Tset, hWopen, hWne, hTthick, hpatch⟩ :=
    piecewise_patch_of_local_orbit_patterns φ hUHopen hUHne hlocalH
  apply eventuallyExactlyZ_of_cyclic_bound_and_general_patch φ hφdense
    hWopen hWne hzero hparent hexact hTthick hpatch
  · intro p hp
    exact hp
  · exact hcyclic
end Erdos336
end

-- MODULE Normalization
section
namespace Erdos336
def TranslateNatSet (A : Set ℕ) (b : ℕ) : Set ℤ :=
  {z | ∃ a : ℕ, a ∈ A ∧ z = (a : ℤ) - (b : ℤ)}
private lemma sum_map_nat_sub (xs : List ℕ) (b : ℕ) :
    (xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))).sum =
      (xs.sum : ℤ) - (xs.length : ℤ) * (b : ℤ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
        Nat.cast_add, Nat.cast_one]
      ring
theorem zero_mem_translateNatSet {A : Set ℕ} {b : ℕ} (hb : b ∈ A) :
    (0 : ℤ) ∈ TranslateNatSet A b := by
  exact ⟨b, hb, by simp⟩
theorem eventuallyWithOneExtra_translate
    {A : Set ℕ} {h b : ℕ}
    (hatMost : EventuallyAtMost A h) :
    EventuallyWithOneExtra (TranslateNatSet A b) (-(b : ℤ)) h := by
  obtain ⟨N, hN⟩ := hatMost
  refine ⟨(N : ℤ), ?_⟩
  intro n hn
  have hn0 : 0 ≤ n := by omega
  let m : ℕ := n.toNat + h * b
  have hmcast : (m : ℤ) = n + (h : ℤ) * (b : ℤ) := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hn0]
  have hmN : N ≤ m := by
    have hprod : 0 ≤ (h : ℤ) * (b : ℤ) := mul_nonneg (by positivity) (by positivity)
    have hcastN : (N : ℤ) ≤ (m : ℤ) := by rw [hmcast]; omega
    exact_mod_cast hcastN
  obtain ⟨k, hkh, xs, hlen, hxmem, hxsum⟩ := hN m hmN
  let j := h - k
  refine ⟨j, Nat.sub_le _ _, ?_⟩
  have hlen' : k = h - j := by
    dsimp [j]
    omega
  let ys : List ℤ := xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))
  refine ⟨ys, ?_, ?_, ?_⟩
  · dsimp [ys]
    simp [hlen, hlen']
  · intro z hz
    simp only [ys, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, hxmem a ha, rfl⟩
  · rw [show ys.sum = (m : ℤ) - (k : ℤ) * (b : ℤ) by
      dsimp [ys]
      rw [sum_map_nat_sub, hlen, hxsum]]
    rw [hmcast]
    dsimp [j]
    have hsub : ((h - k : ℕ) : ℤ) = (h : ℤ) - (k : ℤ) := by omega
    rw [hsub]
    ring
theorem eventuallyExactlyZ_translate
    {A : Set ℕ} {q b : ℕ}
    (hexact : EventuallyExactly A q) :
    EventuallyExactlyZ (TranslateNatSet A b) q := by
  obtain ⟨N, hN⟩ := hexact
  refine ⟨(N : ℤ), ?_⟩
  intro n hn
  have hn0 : 0 ≤ n := by omega
  let m : ℕ := n.toNat + q * b
  have hmcast : (m : ℤ) = n + (q : ℤ) * (b : ℤ) := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hn0]
  have hmN : N ≤ m := by
    have hprod : 0 ≤ (q : ℤ) * (b : ℤ) := mul_nonneg (by positivity) (by positivity)
    have hcastN : (N : ℤ) ≤ (m : ℤ) := by rw [hmcast]; omega
    exact_mod_cast hcastN
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hN m hmN
  let ys : List ℤ := xs.map (fun a : ℕ => (a : ℤ) - (b : ℤ))
  refine ⟨ys, by simp [ys, hlen], ?_, ?_⟩
  · intro z hz
    simp only [ys, List.mem_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, hxmem a ha, rfl⟩
  · dsimp [ys]
    rw [sum_map_nat_sub, hlen, hxsum, hmcast]
    ring
private lemma lift_translate_list
    {A : Set ℕ} {b : ℕ} (zs : List ℤ)
    (hzs : ∀ z ∈ zs, z ∈ TranslateNatSet A b) :
    ∃ xs : List ℕ,
      xs.length = zs.length ∧
      (∀ a ∈ xs, a ∈ A) ∧
      (xs.sum : ℤ) = zs.sum + (zs.length : ℤ) * (b : ℤ) := by
  induction zs with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons z zs ih =>
      obtain ⟨a, haA, hza⟩ := hzs z (by simp)
      have htail : ∀ w ∈ zs, w ∈ TranslateNatSet A b := by
        intro w hw
        exact hzs w (by simp [hw])
      obtain ⟨xs, hlen, hxmem, hxsum⟩ := ih htail
      refine ⟨a :: xs, by simp [hlen], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact haA
        · exact hxmem x hx
      · simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hxsum, hza]
        ring
theorem eventuallyExactly_of_eventuallyExactlyZ_translate
    {A : Set ℕ} {q b : ℕ}
    (hexact : EventuallyExactlyZ (TranslateNatSet A b) q) :
    EventuallyExactly A q := by
  obtain ⟨N, hN⟩ := hexact
  let N0 : ℕ := (N + (q : ℤ) * (b : ℤ)).toNat + 1
  refine ⟨N0, ?_⟩
  intro n hn
  let m : ℤ := (n : ℤ) - (q : ℤ) * (b : ℤ)
  have hmN : N ≤ m := by
    have hNbound : N + (q : ℤ) * (b : ℤ) < (N0 : ℕ) := by
      dsimp [N0]
      have hle : N + (q : ℤ) * (b : ℤ) ≤
          ((N + (q : ℤ) * (b : ℤ)).toNat : ℤ) := by
        rcases le_total 0 (N + (q : ℤ) * (b : ℤ)) with hp | hnneg
        · rw [Int.toNat_of_nonneg hp]
        · have hz : (0 : ℤ) ≤
              ((N + (q : ℤ) * (b : ℤ)).toNat : ℤ) := by positivity
          omega
      omega
    have hN0n : (N0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    dsimp [m]
    omega
  obtain ⟨zs, hlen, hzmem, hzsum⟩ := hN m hmN
  obtain ⟨xs, hxslen, hxmem, hxsum⟩ := lift_translate_list zs hzmem
  refine ⟨xs, by simpa [hlen] using hxslen, hxmem, ?_⟩
  have hxsum' := hxsum
  rw [hlen, hzsum] at hxsum'
  dsimp [m] at hxsum'
  have : (xs.sum : ℤ) = (n : ℤ) := by linarith
  exact_mod_cast this
theorem eventuallyAtMost_nonempty
    {A : Set ℕ} {h : ℕ} (hatMost : EventuallyAtMost A h) : A.Nonempty := by
  obtain ⟨N, hN⟩ := hatMost
  obtain ⟨k, hk, xs, hlen, hxmem, hxsum⟩ := hN (N + 1) (by omega)
  have hxs : xs ≠ [] := by
    intro he
    subst xs
    simp at hxsum
  obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_ne_nil hxs
  exact ⟨a, hxmem a (by simp)⟩
end Erdos336
end

-- MODULE ExtremalExistence
section
namespace Erdos336
open Filter
theorem admissible_one {r : ℕ} (hr : 1 ≤ r) : Admissible r 1 := by
  refine ⟨Set.univ, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    intro n _hn
    refine ⟨1, hr, ?_⟩
    exact ⟨[n], by simp, by simp, by simp⟩
  · constructor
    · refine ⟨0, ?_⟩
      intro n _hn
      exact ⟨[n], by simp, by simp, by simp⟩
    · intro j hj hzero
      have hj0 : j = 0 := by omega
      subst j
      obtain ⟨N, hN⟩ := hzero
      obtain ⟨xs, hlen, _hmem, hsum⟩ := hN (N + 1) (by omega)
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst xs
      simp at hsum
theorem cyclicRemovalBound_of_le {h H M : ℕ} (hh : h ≤ H)
    (hH : CyclicRemovalBound H M) : CyclicRemovalBound h M := by
  intro N hN A x hzero hparent hexact y
  apply hH N hN A x hzero
  · intro z
    apply groupRepExactly_of_atMost_of_zero
    · exact ⟨h, hh, hparent z⟩
    · exact Or.inl hzero
  · exact hexact
theorem exists_cyclicRemovalBound_of_eventually
    {M : ℕ → ℕ}
    (hMev : ∀ᶠ h : ℕ in atTop, CyclicRemovalBound h (M h))
    (h : ℕ) : ∃ C : ℕ, CyclicRemovalBound h C := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hMev
  let H := max a h
  refine ⟨M H, cyclicRemovalBound_of_le (Nat.le_max_right a h) ?_⟩
  exact ha H (Nat.le_max_left a h)
theorem admissible_upper_of_one_cyclic_bound
    {r k M : ℕ} (_hr : 2 ≤ r) (hadm : Admissible r k)
    (hM : CyclicRemovalBound (r + 1) M) :
    k ≤ M + 4 * r + r := by
  obtain ⟨A, hatMost, horder⟩ := hadm
  obtain ⟨b, hbA⟩ := eventuallyAtMost_nonempty hatMost
  let D : Set ℤ := TranslateNatSet A b
  have hzeroD : (0 : ℤ) ∈ D := zero_mem_translateNatSet hbA
  have hparent : EventuallyWithOneExtra D (-(b : ℤ)) r :=
    eventuallyWithOneExtra_translate hatMost
  have hexactD : EventuallyExactlyZ D k :=
    eventuallyExactlyZ_translate horder.1
  have hboundD : EventuallyExactlyZ D (M + 4 * r + r) :=
    eventuallyExactlyZ_of_cyclic_bound_auto_patch hzeroD hparent hexactD hM
  have hboundA : EventuallyExactly A (M + 4 * r + r) :=
    eventuallyExactly_of_eventuallyExactlyZ_translate hboundD
  by_contra hnot
  exact horder.2 _ (Nat.lt_of_not_ge hnot) hboundA
theorem exists_extremalFunction_of_eventual_cyclicRemovalBound
    {M : ℕ → ℕ}
    (hMev : ∀ᶠ h : ℕ in atTop, CyclicRemovalBound h (M h)) :
    ∃ H : ℕ → ℕ, IsExtremalFunction H := by
  classical
  have hAll : ∀ r : ℕ, ∃ C : ℕ, CyclicRemovalBound (r + 1) C := by
    intro r
    exact exists_cyclicRemovalBound_of_eventually hMev (r + 1)
  choose C hC using hAll
  let U : ℕ → ℕ := fun r => C r + 4 * r + r
  let H : ℕ → ℕ := fun r => Nat.findGreatest (Admissible r) (U r)
  refine ⟨H, ?_⟩
  intro r hr
  have hbase : Admissible r 1 := admissible_one (by omega)
  have hbaseBound : 1 ≤ U r := by
    dsimp [U]
    omega
  constructor
  · dsimp [H]
    exact Nat.findGreatest_spec hbaseBound hbase
  · intro k hk
    have hkU : k ≤ U r := by
      dsimp [U]
      exact admissible_upper_of_one_cyclic_bound hr hk (hC r)
    dsimp [H]
    exact Nat.le_findGreatest hkU hk
end Erdos336
end

-- MODULE LowerConstruction
section
namespace Erdos336.Problem336
def lowerModulus (u : ℕ) : ℕ := 3 * u ^ 2 + 4 * u + 1
def lowerStep (u : ℕ) : ℕ := 3 * u + 3
lemma lower_modulus_identity (u : ℕ) :
    lowerModulus u + (2 * u + 2) = (u + 1) * lowerStep u := by
  simp [lowerModulus, lowerStep]
  ring
theorem lower_cyclic_cover_multiple_three
    (u n : ℕ) (hu : 1 ≤ u) (hn : n < lowerModulus u) :
    ∃ Q R : ℕ,
      1 ≤ Q + R ∧ Q + R ≤ 3 * u ∧
      (Q * lowerStep u + R = n ∨
        Q * lowerStep u + R = n + lowerModulus u) := by
  by_cases hn0 : n = 0
  · subst n
    refine ⟨u, u + 1, by omega, by omega, Or.inr ?_⟩
    simp [lowerModulus, lowerStep]
    ring
  let x := lowerStep u
  let q := n / x
  let r := n % x
  have hxpos : 0 < x := by simp [x, lowerStep]
  have hrx : r < x := Nat.mod_lt n hxpos
  have hnqr : n = q * x + r := by
    dsimp [q, r]
    simpa [Nat.mul_comm] using (Nat.div_add_mod n x).symm
  have hqx : q ≤ u := by
    by_contra hnot
    have huq : u + 1 ≤ q := by omega
    have hmul : (u + 1) * x ≤ q * x :=
      Nat.mul_le_mul_right x huq
    have hgap : lowerModulus u < (u + 1) * x := by
      dsimp [x]
      simp [lowerModulus, lowerStep]
      nlinarith
    omega
  have hsumpos : 0 < q + r := by
    by_contra hz
    have hzero : q + r = 0 := Nat.eq_zero_of_not_pos hz
    obtain ⟨hq0, hr0⟩ := Nat.add_eq_zero_iff.mp hzero
    rw [hq0, hr0] at hnqr
    simp only [zero_mul, zero_add] at hnqr
    exact hn0 hnqr
  by_cases hqu : q = u
  · have hn_expand : n = u * x + r := by simpa [hqu] using hnqr
    have hg_split : lowerModulus u = u * x + (u + 1) := by
      dsimp [x]
      simp [lowerModulus, lowerStep]
      ring
    have hru : r ≤ u := by omega
    refine ⟨q, r, hsumpos, by omega, Or.inl ?_⟩
    · simpa [x] using hnqr.symm
  · have hq_lt : q < u := lt_of_le_of_ne hqx hqu
    by_cases hshort : q + r ≤ 3 * u
    · refine ⟨q, r, hsumpos, hshort, Or.inl ?_⟩
      · simpa [x] using hnqr.symm
    · have hrlarge : 2 * u + 2 ≤ r := by omega
      have hr_upper : r ≤ 3 * u + 2 := by
        dsimp [x, lowerStep] at hrx
        omega
      let Q := q + u + 1
      let R := r - (2 * u + 2)
      have hr_split : R + (2 * u + 2) = r := by
        dsimp [R]
        omega
      have hRle : R ≤ r := by exact Nat.sub_le r (2 * u + 2)
      refine ⟨Q, R, by omega, ?_, Or.inr ?_⟩
      · dsimp [Q]
        omega
      · change Q * x + R = n + lowerModulus u
        have hQx : Q * x = q * x + (u + 1) * x := by
          dsimp [Q]
          ring
        have hid : (u + 1) * x = lowerModulus u + (2 * u + 2) := by
          simpa [x] using (lower_modulus_identity u).symm
        rw [hQx, hid]
        omega
theorem lower_step_sub_one_coprime (u : ℕ) :
    (lowerStep u - 1).Coprime (lowerModulus u) := by
  have hid :
      (lowerStep u - 1) * (lowerStep u - 1) =
        lowerModulus u * 3 + 1 := by
    simp [lowerStep, lowerModulus]
    ring
  change Nat.gcd (lowerStep u - 1) (lowerModulus u) = 1
  apply Nat.dvd_one.mp
  have hleft : Nat.gcd (lowerStep u - 1) (lowerModulus u) ∣
      (lowerStep u - 1) * (lowerStep u - 1) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hright : Nat.gcd (lowerStep u - 1) (lowerModulus u) ∣
      lowerModulus u * 3 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  rw [hid] at hleft
  exact (Nat.dvd_add_iff_right hright).mpr hleft
theorem lower_difference_hits_every_residue
    (u n : ℕ) (_hu : 1 ≤ u) :
    ∃ j : ℕ, j < lowerModulus u ∧
      (lowerStep u - 1) * j % lowerModulus u = n % lowerModulus u := by
  have hg : lowerModulus u ≠ 0 := by
    simp [lowerModulus]
  exact Nat.exists_mul_mod_eq_of_coprime n
    (lower_step_sub_one_coprime u) hg
end Erdos336.Problem336
end

-- MODULE FiniteTwoPointExponent
section
namespace Erdos336.Problem336
open Erdos336
def lowerResidues (u : ℕ) : Set (ZMod (lowerModulus u)) :=
  {z | z = 1 ∨ z = (lowerStep u : ZMod (lowerModulus u))}
private lemma lower_modulus_pos (u : ℕ) : 0 < lowerModulus u := by
  simp [lowerModulus]
lemma lowerResidues_sum_normal_form
    (u : ℕ) (xs : List (ZMod (lowerModulus u)))
    (hxs : ∀ z ∈ xs, z ∈ lowerResidues u) :
    ∃ j : ℕ, j ≤ xs.length ∧
      xs.sum = (xs.length : ZMod (lowerModulus u)) +
        (j : ZMod (lowerModulus u)) *
          ((lowerStep u : ZMod (lowerModulus u)) - 1) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a xs ih =>
      have ha := hxs a (by simp)
      have htail : ∀ z ∈ xs, z ∈ lowerResidues u := by
        intro z hz
        exact hxs z (by simp [hz])
      obtain ⟨j, hj, hsum⟩ := ih htail
      rcases ha with ha | ha
      · refine ⟨j, by simp; omega, ?_⟩
        rw [List.sum_cons, ha, hsum]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
      · refine ⟨j + 1, by simp; omega, ?_⟩
        rw [List.sum_cons, ha, hsum]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        ring
theorem lowerResidues_all_exact
    (u : ℕ) (hu : 1 ≤ u) (y : ZMod (lowerModulus u)) :
    GroupRepExactly (lowerResidues u) (lowerModulus u - 1) y := by
  let g := lowerModulus u
  let x := lowerStep u
  let k := g - 1
  let z : ZMod g := y - (k : ZMod g)
  let n := z.val
  obtain ⟨j, hjg, hjmod⟩ := lower_difference_hits_every_residue u n hu
  have hjk : j ≤ k := by
    dsimp [k, g]
    omega
  let xs : List (ZMod g) :=
    List.replicate j (x : ZMod g) ++ List.replicate (k - j) 1
  refine ⟨xs, ?_, ?_, ?_⟩
  · dsimp [xs]
    simp [hjk, k, g]
  · intro a ha
    simp only [xs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have : NeZero g := ⟨by dsimp [g]; exact Nat.ne_of_gt (lower_modulus_pos u)⟩
    have hjz :
        (((lowerStep u - 1) * j : ℕ) : ZMod g) = (n : ZMod g) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ g).mpr
      simpa [g] using hjmod
    have hnz : (n : ZMod g) = z := by
      exact ZMod.natCast_zmod_val z
    simp only [xs, List.sum_append, List.sum_replicate]
    simp only [nsmul_eq_mul]
    rw [show (x : ZMod g) = 1 + ((lowerStep u : ZMod g) - 1) by
      dsimp [x]; ring]
    rw [show (((lowerStep u - 1) * j : ℕ) : ZMod g) =
      (j : ZMod g) * ((lowerStep u : ZMod g) - 1) by
        rw [Nat.cast_mul, Nat.cast_sub (by simp [lowerStep])]
        ring] at hjz
    rw [Nat.cast_sub hjk]
    calc
      (j : ZMod g) * (1 + ((lowerStep u : ZMod g) - 1)) +
          ((k : ZMod g) - (j : ZMod g)) * 1 =
        (k : ZMod g) +
          (j : ZMod g) * ((lowerStep u : ZMod g) - 1) := by ring
      _ = (k : ZMod g) + (n : ZMod g) := by rw [hjz]
      _ = y := by rw [hnz]; dsimp [z]; ring
theorem lowerResidues_not_all_exact_before
    (u l : ℕ) (_hu : 1 ≤ u) (hl : l < lowerModulus u - 1) :
    ¬ (∀ y : ZMod (lowerModulus u), GroupRepExactly (lowerResidues u) l y) := by
  let g := lowerModulus u
  let x := lowerStep u
  let d : ZMod g := (x : ZMod g) - 1
  let y : ZMod g := (l : ZMod g) + (l + 1 : ℕ) * d
  intro hall
  obtain ⟨xs, hlen, hmem, hsum⟩ := hall y
  obtain ⟨j, hjl, hnormal⟩ := lowerResidues_sum_normal_form u xs hmem
  have hnormal' : xs.sum = (l : ZMod g) + (j : ZMod g) * d := by
    simpa [hlen, d, x, g] using hnormal
  have heq : (j : ZMod g) * d = (l + 1 : ℕ) * d := by
    dsimp [y] at hsum
    rw [hsum] at hnormal'
    exact add_left_cancel hnormal'.symm
  have hdunit : IsUnit d := by
    dsimp [d, x, g]
    rw [show (lowerStep u : ZMod (lowerModulus u)) - 1 =
      (lowerStep u - 1 : ℕ) by
        have : 1 ≤ lowerStep u := by simp [lowerStep]
        rw [Nat.cast_sub this]
        rfl]
    exact (ZMod.isUnit_iff_coprime (lowerStep u - 1) (lowerModulus u)).mpr
      (lower_step_sub_one_coprime u)
  have hcast : (j : ZMod g) = (l + 1 : ℕ) :=
    hdunit.mul_right_cancel heq
  have hdiffpos : 0 < l + 1 - j := by omega
  have hdiffsmall : l + 1 - j < g := by
    dsimp [g]
    omega
  have hzero : ((l + 1 - j : ℕ) : ZMod g) = 0 := by
    rw [Nat.cast_sub (by omega)]
    rw [hcast]
    simp
  have hgdiv : g ∣ l + 1 - j :=
    (ZMod.natCast_eq_zero_iff (l + 1 - j) g).mp hzero
  exact (Nat.not_dvd_of_pos_of_lt hdiffpos hdiffsmall) hgdiv
end Erdos336.Problem336
end

-- MODULE PeriodicLift
section
namespace Erdos336
def PeriodicLift {g : ℕ} (E : Set (ZMod g)) : Set ℕ :=
  {n | (n : ZMod g) ∈ E}
private lemma cast_sum_map_val {g : ℕ} [NeZero g]
    (ys : List (ZMod g)) :
    (((ys.map ZMod.val).sum : ℕ) : ZMod g) = ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      rw [ZMod.natCast_zmod_val]
private lemma sum_map_val_le {g : ℕ} [NeZero g]
    (ys : List (ZMod g)) :
    (ys.map ZMod.val).sum ≤ ys.length * g := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hy : y.val ≤ g := Nat.le_of_lt (ZMod.val_lt y)
      calc
        y.val + (ys.map ZMod.val).sum ≤ g + ys.length * g :=
          Nat.add_le_add hy ih
        _ = (ys.length + 1) * g := by ring
        _ = (Nat.succ ys.length) * g := by simp [Nat.succ_eq_add_one]
theorem natRep_of_groupRep_periodic_of_large
    {g k n : ℕ} (hg : 0 < g) (hk : 0 < k)
    {E : Set (ZMod g)}
    (hn : k * g ≤ n)
    (hrep : GroupRepExactly E k (n : ZMod g)) :
    RepresentsExactly (PeriodicLift E) k n := by
  let : NeZero g := ⟨Nat.ne_of_gt hg⟩
  obtain ⟨ys, hlen, hymem, hysum⟩ := hrep
  have hysne : ys ≠ [] := by
    intro he
    subst ys
    simp at hlen
    omega
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hysne
  let tailVals : List ℕ := ys.map ZMod.val
  let s : ℕ := y.val + tailVals.sum
  have hs_cast : (s : ZMod g) = (n : ZMod g) := by
    calc
      (s : ZMod g) =
          (((List.map ZMod.val (y :: ys)).sum : ℕ) : ZMod g) := by
            simp [s, tailVals]
      _ = (y :: ys).sum := cast_sum_map_val (g := g) (y :: ys)
      _ = (n : ZMod g) := hysum
  have hs_bound : s ≤ k * g := by
    have hbound := sum_map_val_le (g := g) (y :: ys)
    rw [hlen] at hbound
    exact hbound
  have hsn : s ≤ n := hs_bound.trans hn
  have hsmod : s ≡ n [MOD g] :=
    (ZMod.natCast_eq_natCast_iff s n g).mp hs_cast
  obtain ⟨t, hnt⟩ := (Nat.modEq_iff_exists_eq_add hsn).mp hsmod
  let xs : List ℕ := (y.val + g * t) :: tailVals
  refine ⟨xs, ?_, ?_, ?_⟩
  · dsimp [xs, tailVals]
    simp only [List.length_map]
    simpa using hlen
  · intro a ha
    simp only [xs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · change ((y.val + g * t : ℕ) : ZMod g) ∈ E
      have hyE : y ∈ E := hymem y (by simp)
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hyE
    · change (a : ZMod g) ∈ E
      simp only [tailVals, List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      simpa using hymem z (by simp [hz])
  · dsimp [xs, s, tailVals] at hnt ⊢
    omega
theorem eventuallyExactly_periodic_of_all_groupRep
    {g k : ℕ} (hg : 0 < g) (hk : 0 < k) {E : Set (ZMod g)}
    (hall : ∀ y : ZMod g, GroupRepExactly E k y) :
    EventuallyExactly (PeriodicLift E) k := by
  refine ⟨k * g, ?_⟩
  intro n hn
  exact natRep_of_groupRep_periodic_of_large hg hk hn (hall (n : ZMod g))
private lemma cast_sum_nat_list {R : Type*} [AddCommMonoidWithOne R]
    (xs : List ℕ) :
    (List.map (fun a : ℕ => (a : R)) xs).sum = (xs.sum : R) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
theorem eventuallyAtMost_periodic_of_groupRepAtMost
    {g h : ℕ} (hg : 0 < g) {E : Set (ZMod g)}
    (hall : ∀ y : ZMod g, ∃ k : ℕ,
      0 < k ∧ k ≤ h ∧ GroupRepExactly E k y) :
    EventuallyAtMost (PeriodicLift E) h := by
  refine ⟨h * g, ?_⟩
  intro n hn
  obtain ⟨k, hkpos, hkh, hkrep⟩ := hall (n : ZMod g)
  refine ⟨k, hkh, ?_⟩
  apply natRep_of_groupRep_periodic_of_large hg hkpos
  · exact (Nat.mul_le_mul_right g hkh).trans hn
  · exact hkrep
theorem groupRep_of_natRep_periodic
    {g k n : ℕ} {E : Set (ZMod g)}
    (hrep : RepresentsExactly (PeriodicLift E) k n) :
    GroupRepExactly E k (n : ZMod g) := by
  obtain ⟨xs, hlen, hxmem, hxsum⟩ := hrep
  refine ⟨List.map (fun a : ℕ => (a : ZMod g)) xs, by simp [hlen], ?_, ?_⟩
  · intro y hy
    obtain ⟨a : ℕ, ha, hay⟩ := List.mem_map.mp hy
    subst y
    exact hxmem a ha
  · rw [← hxsum]
    exact cast_sum_nat_list xs
theorem not_eventuallyExactly_periodic_of_missing
    {g k : ℕ} (hg : 0 < g) {E : Set (ZMod g)}
    (hmiss : ∃ y : ZMod g, ¬ GroupRepExactly E k y) :
    ¬ EventuallyExactly (PeriodicLift E) k := by
  rintro ⟨N, hN⟩
  obtain ⟨y, hy⟩ := hmiss
  let : NeZero g := ⟨Nat.ne_of_gt hg⟩
  let t : ℕ := N + 1
  let n : ℕ := y.val + t * g
  have hNn : N ≤ n := by
    dsimp [n, t]
    nlinarith
  have hncast : (n : ZMod g) = y := by
    dsimp [n]
    simp [Nat.cast_add, Nat.cast_mul]
  apply hy
  rw [← hncast]
  exact groupRep_of_natRep_periodic (hN n hNn)
end Erdos336
end

-- MODULE LowerPeriodicBasis
section
namespace Erdos336.Problem336
open Erdos336
private lemma lower_modulus_pos' (u : ℕ) : 0 < lowerModulus u := by
  simp [lowerModulus]
theorem lowerResidues_groupRepAtMost
    (u : ℕ) (hu : 1 ≤ u) (y : ZMod (lowerModulus u)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3 * u ∧
      GroupRepExactly (lowerResidues u) k y := by
  let g := lowerModulus u
  let x := lowerStep u
  let n := y.val
  have : NeZero g := ⟨by dsimp [g]; exact Nat.ne_of_gt (lower_modulus_pos' u)⟩
  have hn : n < lowerModulus u := by
    dsimp [n, g] at *
    exact ZMod.val_lt y
  obtain ⟨Q, R, hpos, hle, heq⟩ :=
    lower_cyclic_cover_multiple_three u n hu hn
  let k := Q + R
  let xs : List (ZMod g) :=
    List.replicate Q (x : ZMod g) ++ List.replicate R 1
  refine ⟨k, hpos, hle, xs, ?_, ?_, ?_⟩
  · simp [xs, k]
  · intro a ha
    simp only [xs, List.mem_append, List.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  · have hny : (n : ZMod g) = y := by
      dsimp [n]
      exact ZMod.natCast_zmod_val y
    simp only [xs, List.sum_append, List.sum_replicate, nsmul_eq_mul]
    have hcast : ((Q * lowerStep u + R : ℕ) : ZMod g) = y := by
      rcases heq with heq | heq
      · rw [heq]
        exact hny
      · rw [heq, Nat.cast_add]
        dsimp [g] at *
        rw [ZMod.natCast_self, add_zero]
        exact hny
    rw [show (Q : ZMod g) * (x : ZMod g) + (R : ZMod g) * 1 =
      ((Q * lowerStep u + R : ℕ) : ZMod g) by
        dsimp [x]
        push_cast
        ring]
    exact hcast
theorem lowerPeriodic_eventuallyAtMost
    (u : ℕ) (hu : 1 ≤ u) :
    EventuallyAtMost (PeriodicLift (lowerResidues u)) (3 * u) := by
  apply eventuallyAtMost_periodic_of_groupRepAtMost (lower_modulus_pos' u)
  exact lowerResidues_groupRepAtMost u hu
theorem lowerPeriodic_hasExactOrder
    (u : ℕ) (hu : 1 ≤ u) :
    HasExactOrder (PeriodicLift (lowerResidues u)) (lowerModulus u - 1) := by
  constructor
  · apply eventuallyExactly_periodic_of_all_groupRep
      (lower_modulus_pos' u)
    · simp only [tsub_pos_iff_lt]
      simp [lowerModulus]
      omega
    · exact lowerResidues_all_exact u hu
  · intro l hl
    apply not_eventuallyExactly_periodic_of_missing (lower_modulus_pos' u)
    have hnotall := lowerResidues_not_all_exact_before u l hu hl
    push Not at hnotall
    exact hnotall
theorem lowerPeriodic_admissible
    (u : ℕ) (hu : 1 ≤ u) :
    Admissible (3 * u) (3 * u ^ 2 + 4 * u) := by
  refine ⟨PeriodicLift (lowerResidues u),
    lowerPeriodic_eventuallyAtMost u hu, ?_⟩
  simpa [lowerModulus] using lowerPeriodic_hasExactOrder u hu
end Erdos336.Problem336
end

-- MODULE ExtremalLowerBound
section
namespace Erdos336
theorem Admissible.mono_variable_order
    {r r' k : ℕ} (hrr' : r ≤ r') (hadm : Admissible r k) :
    Admissible r' k := by
  obtain ⟨A, ⟨N, hN⟩, hexact⟩ := hadm
  refine ⟨A, ⟨N, ?_⟩, hexact⟩
  intro n hn
  obtain ⟨j, hjr, hrep⟩ := hN n hn
  exact ⟨j, hjr.trans hrr', hrep⟩
theorem extremal_lower_bound_floor_thirds
    {H : ℕ → ℕ} (hH : IsExtremalFunction H)
    {r : ℕ} (hr : 3 ≤ r) :
    3 * (r / 3) ^ 2 + 4 * (r / 3) ≤ H r := by
  let u := r / 3
  have hu : 1 ≤ u := by dsimp [u]; omega
  have h3u : 3 * u ≤ r := by dsimp [u]; omega
  have hadm0 : Admissible (3 * u) (3 * u ^ 2 + 4 * u) :=
    Erdos336.Problem336.lowerPeriodic_admissible u hu
  have hadm : Admissible r (3 * u ^ 2 + 4 * u) :=
    hadm0.mono_variable_order h3u
  exact (hH r (by omega)).2 _ hadm
end Erdos336
end

-- MODULE LowerAsymptotic
section
namespace Erdos336
open Filter Topology
theorem tendsto_floor_thirds_ratio :
    Tendsto (fun r : ℕ => ((r / 3 : ℕ) : ℝ) / (r : ℝ)) atTop
      (𝓝 (1 / 3 : ℝ)) := by
  have hreal :
      Tendsto (fun x : ℝ => (⌊(1 / 3 : ℝ) * x⌋₊ : ℝ) / x) atTop
        (𝓝 (1 / 3 : ℝ)) :=
    tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (1 / 3 : ℝ)) (by positivity)
  have hcast : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  convert hreal.comp hcast using 1
  ext r
  congr 1
  rw [show (1 / 3 : ℝ) * (r : ℝ) = (r : ℝ) / (3 : ℕ) by norm_num; ring]
  exact_mod_cast (Nat.floor_div_eq_div (K := ℝ) r 3).symm
theorem tendsto_floor_thirds_lower_expression :
    Tendsto
      (fun r : ℕ =>
        ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hu := tendsto_floor_thirds_ratio
  have hinv : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hmain :
      Tendsto
        (fun r : ℕ =>
          3 * (((r / 3 : ℕ) : ℝ) / (r : ℝ)) ^ 2 +
            4 * (((r / 3 : ℕ) : ℝ) / (r : ℝ)) * ((1 : ℝ) / (r : ℝ)))
        atTop (𝓝 (1 / 3 : ℝ)) := by
    convert
      (tendsto_const_nhds.mul (hu.pow 2)).add
        ((tendsto_const_nhds.mul hu).mul hinv) using 1; norm_num
  apply hmain.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
theorem extremal_eventually_lower_one_third
    {H : ℕ → ℕ} (hH : IsExtremalFunction H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      (1 / 3 : ℝ) - ε < (H r : ℝ) / (r : ℝ) ^ 2 := by
  have hnear :=
    (Metric.tendsto_nhds.1 tendsto_floor_thirds_lower_expression) ε hε
  filter_upwards [hnear, eventually_ge_atTop 3] with r hrnear hr3
  have hlower := extremal_lower_bound_floor_thirds hH hr3
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hcompare :
      ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2 ≤
        (H r : ℝ) / (r : ℝ) ^ 2 := by
    gcongr
  have habs :
      |(((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2) -
          (1 / 3 : ℝ)| < ε := by
    simpa [Real.dist_eq] using hrnear
  have := (abs_lt.mp habs).1
  linarith
end Erdos336
end

-- MODULE ConditionalFinal
section
namespace Erdos336
open Filter Topology
def HasCyclicRemovalUpperThird : Prop :=
  ∃ M : ℕ → ℕ,
    (∀ h : ℕ, CyclicRemovalBound h (M h)) ∧
    Tendsto (fun h : ℕ => (M h : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ))
theorem extremal_upper_of_cyclic_bounds
    {H M : ℕ → ℕ} (hH : IsExtremalFunction H)
    (hM : ∀ h : ℕ, CyclicRemovalBound h (M h))
    {r : ℕ} (hr : 2 ≤ r) :
    H r ≤ M (r + 1) + 4 * r + r := by
  obtain ⟨A, hatMost, horder⟩ := (hH r hr).1
  obtain ⟨b, hbA⟩ := eventuallyAtMost_nonempty hatMost
  let D : Set ℤ := TranslateNatSet A b
  have hzeroD : (0 : ℤ) ∈ D := zero_mem_translateNatSet hbA
  have hparent : EventuallyWithOneExtra D (-(b : ℤ)) r :=
    eventuallyWithOneExtra_translate hatMost
  have hexactD : EventuallyExactlyZ D (H r) :=
    eventuallyExactlyZ_translate horder.1
  have hboundD : EventuallyExactlyZ D (M (r + 1) + 4 * r + r) :=
    eventuallyExactlyZ_of_cyclic_bound_auto_patch hzeroD hparent hexactD
      (hM (r + 1))
  have hboundA : EventuallyExactly A (M (r + 1) + 4 * r + r) :=
    eventuallyExactly_of_eventuallyExactlyZ_translate hboundD
  by_contra hnot
  have hlt : M (r + 1) + 4 * r + r < H r := Nat.lt_of_not_ge hnot
  exact horder.2 _ hlt hboundA
theorem problem336_of_cyclicRemovalUpperThird
    (hfinite : HasCyclicRemovalUpperThird) :
    HasProblem336Value (1 / 3 : ℝ) := by
  obtain ⟨M, hMbound, hMtend⟩ := hfinite
  have hexists : ∃ H : ℕ → ℕ, IsExtremalFunction H :=
    exists_extremalFunction_of_eventual_cyclicRemovalBound
      (Filter.Eventually.of_forall hMbound)
  refine ⟨hexists, ?_⟩
  intro H hH
  let lower : ℕ → ℝ := fun r =>
    ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2
  let upper : ℕ → ℝ := fun r =>
    ((M (r + 1) + 4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2
  have hlower : Tendsto lower atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa [lower] using tendsto_floor_thirds_lower_expression
  have hMshift : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    exact (tendsto_add_atTop_iff_nat 1).2 hMtend
  have hinv : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hratio : Tendsto
      (fun r : ℕ => (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    have hbase : Tendsto
        (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / (r : ℝ))
        atTop (𝓝 1) := by
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      have h : Tendsto (fun r : ℕ => (1 : ℝ) + 1 / (r : ℝ))
          atTop (𝓝 1) := by
        simpa using hone.add hinv
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
      push_cast
      field_simp
    simpa using hbase.pow 2
  have hmain : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have hp : Tendsto
        (fun r : ℕ =>
          ((M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hMshift.mul hratio
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    have hrR : (r : ℝ) ≠ 0 := by positivity
    have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlinear : Tendsto
      (fun r : ℕ => ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hfive : Tendsto (fun _ : ℕ => (5 : ℝ)) atTop (𝓝 5) :=
      tendsto_const_nhds
    have h : Tendsto (fun r : ℕ => (5 : ℝ) * (1 / (r : ℝ)))
        atTop (𝓝 0) := by
      simpa using hfive.mul hinv
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    push_cast
    field_simp
    ring
  have hupper : Tendsto upper atTop (𝓝 (1 / 3 : ℝ)) := by
    have hs : Tendsto
        (fun r : ℕ =>
          (M (r + 1) : ℝ) / (r : ℝ) ^ 2 +
            ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hmain.add hlinear
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    dsimp [upper]
    push_cast
    have hrR : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlower_le : ∀ᶠ r : ℕ in atTop,
      lower r ≤ (H r : ℝ) / (r : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 3] with r hr3
    have hpoint := extremal_lower_bound_floor_thirds hH hr3
    dsimp [lower]
    gcongr
  have hle_upper : ∀ᶠ r : ℕ in atTop,
      (H r : ℝ) / (r : ℝ) ^ 2 ≤ upper r := by
    filter_upwards [eventually_ge_atTop 2] with r hr2
    have hpoint := extremal_upper_of_cyclic_bounds hH hMbound hr2
    dsimp [upper]
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower hupper hlower_le hle_upper
end Erdos336
end

-- MODULE DenseHighPower
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G]
def ExactPower (A : Set G) (j : ℕ) : Set G :=
  {y | GroupRepExactly A j y}
theorem ncard_exactPower_shift (A : Set G) (b : G) (j : ℕ) :
    (ExactPower (ShiftToZero A b) j).ncard = (ExactPower A j).ncard := by
  let f : G → G := fun y => y - j • b
  have hset : ExactPower (ShiftToZero A b) j = f '' ExactPower A j := by
    ext y
    constructor
    · intro hy
      have hrep : GroupRepExactly (ShiftToZero A b) j y := hy
      let x : G := y + j • b
      have hx : GroupRepExactly A j x := by
        apply (groupRepExactly_shift_iff (A := A) (e := b) (x := x)).mpr
        simpa [x]
      refine ⟨x, hx, ?_⟩
      simp [f, x]
    · rintro ⟨x, hx, rfl⟩
      exact groupRepExactly_shift_iff.mp hx
  rw [hset, Set.ncard_image_of_injective]
  intro x y hxy
  dsimp [f] at hxy
  exact sub_left_injective hxy
theorem exactPower_mono_of_zero {A : Set G} (hzero : 0 ∈ A)
    {j h : ℕ} (hjh : j ≤ h) :
    ExactPower A j ⊆ ExactPower A h := by
  intro y hy
  exact groupRepExactly_of_atMost_of_zero ⟨j, hjh, hy⟩ hzero
theorem card_le_mul_ncard_highPower_of_weakCover
    [Fintype G] {B : Set G} {b : G} {h : ℕ} (hb : b ∈ B)
    (hweak : ∀ y : G, GroupRepAtMost B h y) :
    Fintype.card G ≤
      (h + 1) * (ExactPower (ShiftToZero B b) h).ncard := by
  let P : Fin (h + 1) → Set G := fun j => ExactPower B j.1
  have hcover : (Set.univ : Set G) ⊆ ⋃ j, P j := by
    intro y hy
    obtain ⟨j, hjh, hj⟩ := hweak y
    have hjlt : j < h + 1 := by omega
    exact Set.mem_iUnion.2 ⟨⟨j, hjlt⟩, hj⟩
  have hunion : Fintype.card G ≤ ∑ j : Fin (h + 1), (P j).ncard := by
    calc
      Fintype.card G = (Set.univ : Set G).ncard := by simp
      _ ≤ (⋃ j, P j).ncard := Set.ncard_le_ncard hcover
      _ ≤ ∑ j : Fin (h + 1), (P j).ncard :=
        Set.ncard_iUnion_le_of_fintype P
  calc
    Fintype.card G ≤ ∑ j : Fin (h + 1), (P j).ncard := hunion
    _ = ∑ j : Fin (h + 1),
        (ExactPower (ShiftToZero B b) j.1).ncard := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (ncard_exactPower_shift B b j.1).symm
    _ ≤ ∑ _j : Fin (h + 1),
        (ExactPower (ShiftToZero B b) h).ncard := by
      apply Finset.sum_le_sum
      intro j hj
      exact Set.ncard_le_ncard
        (exactPower_mono_of_zero (zero_mem_shiftToZero hb) (Nat.le_of_lt_succ j.2))
    _ = (h + 1) * (ExactPower (ShiftToZero B b) h).ncard := by simp
end Erdos336
end

-- MODULE DyadicSmallDoubling
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G]
theorem exactPower_eq_nsmul (A : Set G) (k : ℕ) :
    ExactPower A k = k • A := by
  ext y
  constructor
  · rintro ⟨xs, hlen, hxmem, hxsum⟩
    subst k
    rw [Set.mem_nsmul]
    let f : Fin xs.length → A := fun i =>
      ⟨xs.get i, hxmem (xs.get i) (List.get_mem xs i)⟩
    refine ⟨f, ?_⟩
    change (List.ofFn (fun i : Fin xs.length => xs.get i)).sum = y
    rw [List.ofFn_get]
    exact hxsum
  · intro hy
    rw [Set.mem_nsmul] at hy
    obtain ⟨f, hf⟩ := hy
    let xs : List G := List.ofFn fun i : Fin k => (f i : G)
    refine ⟨xs, by simp [xs], ?_, hf⟩
    intro x hx
    simp only [xs, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2
theorem exactPower_add (A : Set G) (k l : ℕ) :
    ExactPower A k + ExactPower A l = ExactPower A (k + l) := by
  simp only [exactPower_eq_nsmul, add_nsmul]
lemma nine_pow_mul_le_four_pow_of_growth
    (f : ℕ → ℕ) (m : ℕ)
    (hgrowth : ∀ i : ℕ, i < m → 9 * f i ≤ 4 * f (i + 1)) :
    9 ^ m * f 0 ≤ 4 ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have ih' : 9 ^ m * f 0 ≤ 4 ^ m * f m :=
        ih (fun i hi => hgrowth i (by omega))
      have hm := hgrowth m (by omega)
      calc
        9 ^ (m + 1) * f 0 = 9 * (9 ^ m * f 0) := by ring
        _ ≤ 9 * (4 ^ m * f m) := Nat.mul_le_mul_left 9 ih'
        _ ≤ 4 ^ m * (4 * f (m + 1)) := by
          nlinarith [Nat.zero_le (4 ^ m)]
        _ = 4 ^ (m + 1) * f (m + 1) := by ring
theorem exists_dyadic_small_doubling_of_weakCover
    [Finite G] {B : Set G} {b : G} {h m : ℕ}
    (hb : b ∈ B) (hweak : ∀ y : G, GroupRepAtMost B h y)
    (hscale : 4 ^ m * (h + 1) < 9 ^ m) :
    ∃ i : ℕ, i < m ∧
      4 * (ExactPower (ShiftToZero B b) (2 ^ (i + 1) * h)).ncard <
        9 * (ExactPower (ShiftToZero B b) (2 ^ i * h)).ncard := by
  classical
  let := Fintype.ofFinite G
  let C : Set G := ShiftToZero B b
  let f : ℕ → ℕ := fun i => (ExactPower C (2 ^ i * h)).ncard
  have hdense : Fintype.card G ≤ (h + 1) * f 0 := by
    simpa [f, C] using
      card_le_mul_ncard_highPower_of_weakCover hb hweak
  have htop : f m ≤ Fintype.card G := by
    calc
      f m ≤ (Set.univ : Set G).ncard :=
        Set.ncard_le_ncard (fun _ _ => Set.mem_univ _)
      _ = Fintype.card G := by simp
  by_contra hnot
  push Not at hnot
  have hgrowth : ∀ i : ℕ, i < m → 9 * f i ≤ 4 * f (i + 1) := by
    intro i hi
    simpa [f, C] using hnot i hi
  have hpowers := nine_pow_mul_le_four_pow_of_growth f m hgrowth
  have hpositive : 0 < Fintype.card G := Fintype.card_pos
  have hbad : 9 ^ m * Fintype.card G ≤
      4 ^ m * (h + 1) * Fintype.card G := by
    calc
      9 ^ m * Fintype.card G ≤ 9 ^ m * ((h + 1) * f 0) :=
        Nat.mul_le_mul_left _ hdense
      _ = (h + 1) * (9 ^ m * f 0) := by ring
      _ ≤ (h + 1) * (4 ^ m * f m) :=
        Nat.mul_le_mul_left _ hpowers
      _ = 4 ^ m * (h + 1) * f m := by ring
      _ ≤ 4 ^ m * (h + 1) * Fintype.card G :=
        Nat.mul_le_mul_left _ htop
  nlinarith
end Erdos336
end

-- MODULE BlockScaleSmallDoubling
section
namespace Erdos336
theorem exists_small_doubling_before_block_scale
    {G : Type*} [AddCommGroup G] [Finite G]
    {B : Set G} {b : G} {h K : ℕ}
    (hb : b ∈ B) (hweak : ∀ y : G, GroupRepAtMost B h y)
    (hK : 0 < K) (hh : h + 1 < 128 ^ K) :
    ∃ i : ℕ, i < 6 * K ∧ 2 ^ (i + 1) ≤ 64 ^ K ∧
      4 * (ExactPower (ShiftToZero B b) (2 ^ (i + 1) * h)).ncard <
        9 * (ExactPower (ShiftToZero B b) (2 ^ i * h)).ncard := by
  classical
  let := Fintype.ofFinite G
  have hbase : 4 ^ 6 * 128 < 9 ^ 6 := by norm_num
  have hpow : (4 ^ 6 * 128) ^ K < (9 ^ 6) ^ K :=
    Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hK)
  have hscale : 4 ^ (6 * K) * (h + 1) < 9 ^ (6 * K) := by
    calc
      4 ^ (6 * K) * (h + 1) < 4 ^ (6 * K) * 128 ^ K := by
        exact Nat.mul_lt_mul_of_pos_left hh (by positivity)
      _ = (4 ^ 6 * 128) ^ K := by rw [pow_mul, mul_pow]
      _ < (9 ^ 6) ^ K := hpow
      _ = 9 ^ (6 * K) := by rw [pow_mul]
  obtain ⟨i, hi, hdoub⟩ :=
    exists_dyadic_small_doubling_of_weakCover hb hweak hscale
  refine ⟨i, hi, ?_, hdoub⟩
  have hie : i + 1 ≤ 6 * K := by omega
  calc
    2 ^ (i + 1) ≤ 2 ^ (6 * K) := Nat.pow_le_pow_right (by omega) hie
    _ = 64 ^ K := by norm_num [pow_mul]
end Erdos336
end

-- MODULE DensePowerSaturation
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
omit [Fintype G] in
private lemma image_ofAdd_add (A : Finset G) :
    (A.image Multiplicative.ofAdd) * (A.image Multiplicative.ofAdd) =
      (A + A).image Multiplicative.ofAdd := by
  ext z
  constructor
  · intro hz
    simp only [Finset.mem_mul] at hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hz
    simp only [Finset.mem_image] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    refine Finset.mem_image.2 ⟨x + y, ?_, ?_⟩
    · exact Finset.mem_add.2 ⟨x, hx, y, hy, rfl⟩
    · exact hxy
  · intro hz
    simp only [Finset.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hw
    exact Finset.mem_mul.2 ⟨Multiplicative.ofAdd x,
      Finset.mem_image.2 ⟨x, hx, rfl⟩,
      Multiplicative.ofAdd y, Finset.mem_image.2 ⟨y, hy, rfl⟩, rfl⟩
omit [AddCommGroup G] [Fintype G] in
private lemma card_image_ofAdd (A : Finset G) :
    (A.image Multiplicative.ofAdd).card = A.card := by
  rw [Finset.card_image_of_injective]
  exact Multiplicative.ofAdd.injective
theorem add_self_eq_univ_of_three_mul_lt_two_mul
    (A : Finset G) (hzero : 0 ∈ A)
    (hgen : AddSubgroup.closure (A : Set G) = ⊤)
    (hdbl : 2 * (A + A).card < 3 * A.card) :
    A + A = Finset.univ := by
  let M : Finset (Multiplicative G) := A.image Multiplicative.ofAdd
  have hMM : M * M = (A + A).image Multiplicative.ofAdd := image_ofAdd_add A
  have hcardM : M.card = A.card := card_image_ofAdd A
  have hrat : (((M * M).card : ℕ) : ℚ) < (3 / 2 : ℚ) * M.card := by
    rw [hMM, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, hcardM]
    have hdblQ : (2 : ℚ) * (A + A).card < 3 * A.card := by
      exact_mod_cast hdbl
    linarith
  let H : Subgroup (Multiplicative G) := M.invMulSubgroup hrat
  have honeM : (1 : Multiplicative G) ∈ M := by
    exact Finset.mem_image.2 ⟨0, hzero, rfl⟩
  have hMsub : (M : Set (Multiplicative G)) ⊆ H := by
    intro x hx
    rw [Finset.invMulSubgroup_eq_inv_mul M hrat]
    exact ⟨1, by simpa using honeM, x, hx, by simp⟩
  let K : AddSubgroup G :=
    { carrier := {x | Multiplicative.ofAdd x ∈ H}
      zero_mem' := H.one_mem
      add_mem' := by
        intro x y hx hy
        exact H.mul_mem hx hy
      neg_mem' := by
        intro x hx
        exact H.inv_mem hx }
  have hAK : (A : Set G) ⊆ K := by
    intro x hx
    exact hMsub (Finset.mem_image.2 ⟨x, hx, rfl⟩)
  have hKtop : K = ⊤ := by
    apply le_antisymm le_top
    rw [← hgen, AddSubgroup.closure_le]
    exact hAK
  have hHtop : H = ⊤ := by
    apply (Subgroup.eq_top_iff' H).2
    intro x
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
    change x ∈ K
    rw [hKtop]
    trivial
  have hinvfull : (M⁻¹ * M : Finset (Multiplicative G)) = Finset.univ := by
    apply Finset.coe_injective
    rw [Finset.coe_mul, ← Finset.invMulSubgroup_eq_inv_mul M hrat]
    change (H : Set (Multiplicative G)) = (Finset.univ : Finset (Multiplicative G))
    rw [hHtop]
    simp
  have hprod : M⁻¹ * M = M * M := by
    simpa using
      (Finset.smul_inv_mul_opSMul_eq_mul_of_doubling_lt_three_halves hrat honeM)
  have hMMfull : M * M = Finset.univ := by
    rw [← hprod, hinvfull]
  have himage : (A + A).image Multiplicative.ofAdd = Finset.univ := by
    rw [← hMM, hMMfull]
  apply Finset.eq_univ_iff_forall.2
  intro x
  have hxM : Multiplicative.ofAdd x ∈
      (A + A).image Multiplicative.ofAdd := by
    rw [himage]
    simp
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hxM
  have : y = x := Multiplicative.ofAdd.injective hyx
  simpa [this] using hy
omit [Fintype G] [DecidableEq G] in
theorem closure_exactPower_eq_top
    {D : Set G} (hzero : 0 ∈ D)
    (hexact : ∃ q : ℕ, ExactPower D q = Set.univ)
    {k : ℕ} (hk : 0 < k) :
    AddSubgroup.closure (ExactPower D k) = ⊤ := by
  have hDtop : AddSubgroup.closure D = ⊤ := by
    apply (AddSubgroup.eq_top_iff' (AddSubgroup.closure D)).2
    intro y
    obtain ⟨q, hq⟩ := hexact
    have hy : y ∈ ExactPower D q := by rw [hq]; trivial
    obtain ⟨xs, -, hxmem, hxsum⟩ := hy
    rw [← hxsum]
    have hsum : ∀ ys : List G, (∀ z ∈ ys, z ∈ D) →
        ys.sum ∈ AddSubgroup.closure D := by
      intro ys hys
      induction ys with
      | nil => exact (AddSubgroup.closure D).zero_mem
      | cons x ys ih =>
          apply (AddSubgroup.closure D).add_mem
          · exact AddSubgroup.subset_closure (hys x (by simp))
          · apply ih
            intro z hz
            exact hys z (by simp [hz])
    exact hsum xs hxmem
  apply le_antisymm le_top
  rw [← hDtop]
  apply AddSubgroup.closure_mono
  have hpowOne : ExactPower D 1 = D := by
    simp [exactPower_eq_nsmul]
  have hmono := exactPower_mono_of_zero hzero
    (Nat.one_le_iff_ne_zero.mpr hk.ne')
  intro x hx
  exact hmono (hpowOne.symm ▸ hx)
noncomputable def exactPowerFinset (D : Set G) (k : ℕ) : Finset G :=
  (ExactPower D k).toFinite.toFinset
omit [DecidableEq G] in
@[simp] theorem mem_exactPowerFinset {D : Set G} {k : ℕ} {x : G} :
    x ∈ exactPowerFinset D k ↔ x ∈ ExactPower D k := by
  exact (Set.toFinite (ExactPower D k)).mem_toFinset
omit [DecidableEq G] in
@[simp] theorem coe_exactPowerFinset (D : Set G) (k : ℕ) :
    (exactPowerFinset D k : Set G) = ExactPower D k := by
  classical
  ext x
  simp
omit [DecidableEq G] in
@[simp] theorem card_exactPowerFinset (D : Set G) (k : ℕ) :
    (exactPowerFinset D k).card = (ExactPower D k).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  rfl
private lemma exactPowerFinset_add (D : Set G) (k l : ℕ) :
    exactPowerFinset D k + exactPowerFinset D l =
      exactPowerFinset D (k + l) := by
  classical
  apply Finset.coe_injective
  rw [Finset.coe_add]
  simp only [coe_exactPowerFinset]
  exact exactPower_add D k l
private lemma three_pow_mul_le_two_pow_of_growth
    (f : ℕ → ℕ) (m : ℕ)
    (hgrowth : ∀ i : ℕ, i < m → 3 * f i ≤ 2 * f (i + 1)) :
    3 ^ m * f 0 ≤ 2 ^ m * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have ih' : 3 ^ m * f 0 ≤ 2 ^ m * f m :=
        ih (fun i hi => hgrowth i (by omega))
      have hm := hgrowth m (by omega)
      calc
        3 ^ (m + 1) * f 0 = 3 * (3 ^ m * f 0) := by ring
        _ ≤ 3 * (2 ^ m * f m) := Nat.mul_le_mul_left 3 ih'
        _ ≤ 2 ^ m * (2 * f (m + 1)) := by
          nlinarith [Nat.zero_le (2 ^ m)]
        _ = 2 ^ (m + 1) * f (m + 1) := by ring
lemma dense_saturation_numerical :
    2 ^ 26 * 30000 < 3 ^ 26 := by norm_num
omit [DecidableEq G] in
theorem dense_highPower_saturates
    {D : Set G} (hzero : 0 ∈ D)
    (hexact : ∃ q : ℕ, ExactPower D q = Set.univ)
    {t : ℕ} (ht : 0 < t)
    (hdense : Fintype.card G < 30000 * (ExactPower D t).ncard) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 2 ^ 26 ∧
      ExactPower D (u * t) = Set.univ := by
  classical
  let f : ℕ → ℕ := fun i => (ExactPower D (2 ^ i * t)).ncard
  have htop : ∀ i, f i ≤ Fintype.card G := by
    intro i
    dsimp [f]
    calc
      (ExactPower D (2 ^ i * t)).ncard ≤ (Set.univ : Set G).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card G := by simp
  have fpos : 0 < f 0 := by
    rw [Set.ncard_pos]
    refine ⟨0, ?_⟩
    apply exactPower_mono_of_zero hzero (show 0 ≤ 2 ^ 0 * t by omega)
    exact ⟨[], rfl, by simp, by simp⟩
  by_contra hnot
  push Not at hnot
  have hnolow : ∀ i : ℕ, i < 26 →
      3 * f i ≤ 2 * f (i + 1) := by
    intro i hi
    by_contra hbad
    push Not at hbad
    let A : Finset G := exactPowerFinset D (2 ^ i * t)
    have hAadd : A + A =
        exactPowerFinset D (2 ^ (i + 1) * t) := by
      dsimp [A]
      rw [exactPowerFinset_add]
      congr 2
      ring
    have hzeroA : 0 ∈ A := by
      dsimp [A]
      rw [mem_exactPowerFinset]
      apply exactPower_mono_of_zero hzero (show 0 ≤ 2 ^ i * t by omega)
      exact ⟨[], rfl, by simp, by simp⟩
    have hgenA : AddSubgroup.closure (A : Set G) = ⊤ := by
      dsimp [A]
      rw [coe_exactPowerFinset]
      exact closure_exactPower_eq_top hzero hexact (by positivity)
    have hdblA : 2 * (A + A).card < 3 * A.card := by
      rw [hAadd]
      dsimp [A]
      simp only [card_exactPowerFinset]
      simpa [f] using hbad
    have hfullA := add_self_eq_univ_of_three_mul_lt_two_mul
      A hzeroA hgenA hdblA
    have hfull : ExactPower D (2 ^ (i + 1) * t) = Set.univ := by
      rw [hAadd] at hfullA
      ext x
      have hx := Finset.ext_iff.mp hfullA x
      simpa using hx
    have hu : 2 ^ (i + 1) ≤ 2 ^ 26 :=
      pow_le_pow_right₀ (by omega) (by omega)
    exact hnot (2 ^ (i + 1)) (by positivity) hu hfull
  have hgrow := three_pow_mul_le_two_pow_of_growth f 26 hnolow
  have hden : Fintype.card G < 30000 * f 0 := by simpa [f] using hdense
  have hbad : 3 ^ 26 * f 0 < 2 ^ 26 * 30000 * f 0 := by
    calc
      3 ^ 26 * f 0 ≤ 2 ^ 26 * f 26 := hgrow
      _ ≤ 2 ^ 26 * Fintype.card G := Nat.mul_le_mul_left _ (htop 26)
      _ < 2 ^ 26 * (30000 * f 0) :=
        (Nat.mul_lt_mul_left (by positivity)).2 hden
      _ = 2 ^ 26 * 30000 * f 0 := by ring
  have hnum := dense_saturation_numerical
  nlinarith
end Erdos336
end

-- MODULE DenseProgressionCore
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
lemma dense_progression_core_arithmetic {L : ℕ} (hL : 15 ≤ L) :
    5 * (L + 1 + (L + 1) / 2) ≤ 8 * L := by
  omega
lemma dense_progression_core_density {L V n : ℕ} (hL : 15 ≤ L)
    (hdense : 4 * L * V < 5 * n) :
    (L + 1 + (L + 1) / 2) * V < 2 * n := by
  have hcoef := dense_progression_core_arithmetic hL
  have hmul : 5 * ((L + 1 + (L + 1) / 2) * V) ≤
      8 * (L * V) := by
    nlinarith [Nat.zero_le V]
  have hdense2 : 8 * (L * V) < 10 * n := by nlinarith
  omega
omit [Fintype G] in
theorem groupRepExactly_two_of_reflection_union_bound [Finite G]
    {S : Set G} {y : G} {K : ℕ}
    (hunion : ((S.toFinite.toFinset) ∪
      (S.toFinite.toFinset).image (fun x => y - x)).card ≤ K)
    (hsmall : K < 2 * S.ncard) :
    GroupRepExactly S 2 y := by
  classical
  let := Fintype.ofFinite G
  let A : Finset G := S.toFinite.toFinset
  let R : Finset G := A.image (fun x => y - x)
  have hcardA : A.card = S.ncard := by
    dsimp [A]
    rw [Set.ncard_eq_toFinset_card]
  have hinj : Function.Injective (fun x : G => y - x) :=
    sub_right_injective
  have hcardR : R.card = A.card := by
    dsimp [R]
    exact Finset.card_image_of_injective A hinj
  have hnotdisj : ¬ Disjoint A R := by
    intro hdisj
    have hcardUnion := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ R).card ≤ K := by simpa [A, R] using hunion
    rw [hcardUnion, hcardR, hcardA] at hle
    omega
  obtain ⟨z, hzA, hzR⟩ := Finset.not_disjoint_iff.mp hnotdisj
  obtain ⟨x, hxA, hx⟩ := Finset.mem_image.mp hzR
  refine ⟨[z, x], by simp, ?_, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact S.toFinite.mem_toFinset.mp hzA
    · exact S.toFinite.mem_toFinset.mp hxA
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [← hx]
    abel
def homFiberFinset {m : ℕ} (π : G →+ ZMod m) (z : ZMod m) : Finset G :=
  Finset.univ.filter fun x => π x = z
omit [DecidableEq G] in
@[simp] theorem mem_homFiberFinset {m : ℕ} (π : G →+ ZMod m)
    {z : ZMod m} {x : G} :
    x ∈ homFiberFinset π z ↔ π x = z := by
  simp [homFiberFinset]
omit [DecidableEq G] in
theorem dense_outer_interval_gives_full_fiber_core
    {m : ℕ} (π : G →+ ZMod m) {S : Set G}
    {α : ZMod m} {L V : ℕ}
    (hL : 15 ≤ L)
    (houter : ∀ x ∈ S, ∃ k : ℕ, k ≤ L ∧
      π x = α + (k : ZMod m))
    (hfiber : ∀ z : ZMod m, (homFiberFinset π z).card ≤ V)
    (hdense : 4 * L * V < 5 * S.ncard) :
    let β : ZMod m := α + α + (L - L / 2 : ℕ)
    ∀ s : ℕ, s ≤ L → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly S 2 y := by
  classical
  dsimp only
  intro s hs y hy
  let r : ℕ := L / 2
  let lo : ℕ := min r s
  let hi : ℕ := L + max r s
  let I : Finset ℕ := Finset.Icc lo hi
  let label : ℕ → ZMod m := fun n => α - (r : ZMod m) + (n : ZMod m)
  let J : Finset (ZMod m) := I.image label
  let U : Finset G := J.biUnion (homFiberFinset π)
  let A : Finset G := S.toFinite.toFinset
  let R : Finset G := A.image (fun x => y - x)
  have hA_sub : A ⊆ U := by
    intro x hx
    have hxS : x ∈ S := S.toFinite.mem_toFinset.mp hx
    obtain ⟨k, hk, hπx⟩ := houter x hxS
    let n : ℕ := r + k
    have hnlo : lo ≤ n := by dsimp [lo, n]; omega
    have hnhi : n ≤ hi := by dsimp [hi, n]; omega
    have hnI : n ∈ I := by simp [I, hnlo, hnhi]
    have hlabel : label n = π x := by
      dsimp [label, n, r]
      rw [hπx]
      push_cast
      ring
    have hJ : π x ∈ J := by
      exact Finset.mem_image.2 ⟨n, hnI, hlabel⟩
    dsimp [U]
    rw [Finset.mem_biUnion]
    exact ⟨π x, hJ, by simp [homFiberFinset]⟩
  have hR_sub : R ⊆ U := by
    intro z hz
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hz
    have hxS : x ∈ S := S.toFinite.mem_toFinset.mp hxA
    obtain ⟨k, hk, hπx⟩ := houter x hxS
    let n : ℕ := L + s - k
    have hkn : k ≤ L + s := le_trans hk (Nat.le_add_right L s)
    have hnlo : lo ≤ n := by dsimp [lo, n]; omega
    have hnhi : n ≤ hi := by dsimp [hi, n]; omega
    have hnI : n ∈ I := by simp [I, hnlo, hnhi]
    have hlabel : label n = π (y - x) := by
      rw [map_sub, hy, hπx]
      dsimp [label, n, r]
      rw [Nat.cast_sub hkn, Nat.cast_sub (Nat.div_le_self L 2)]
      push_cast
      ring
    have hJ : π (y - x) ∈ J := by
      exact Finset.mem_image.2 ⟨n, hnI, hlabel⟩
    dsimp [U]
    rw [Finset.mem_biUnion]
    exact ⟨π (y - x), hJ, by simp [homFiberFinset]⟩
  have hIcard : I.card ≤ L + 1 + (L + 1) / 2 := by
    dsimp [I, lo, hi, r]
    rw [Nat.card_Icc]
    omega
  have hJcard : J.card ≤ L + 1 + (L + 1) / 2 :=
    le_trans Finset.card_image_le hIcard
  have hUcard : U.card ≤ (L + 1 + (L + 1) / 2) * V := by
    calc
      U.card ≤ J.card * V := by
        dsimp [U]
        exact Finset.card_biUnion_le_card_mul J (homFiberFinset π) V
          (fun z _ => hfiber z)
      _ ≤ (L + 1 + (L + 1) / 2) * V :=
        Nat.mul_le_mul_right V hJcard
  have hunion : (A ∪ R).card ≤
      (L + 1 + (L + 1) / 2) * V := by
    exact le_trans (Finset.card_le_card (Finset.union_subset hA_sub hR_sub)) hUcard
  have hsmall := dense_progression_core_density hL hdense
  exact groupRepExactly_two_of_reflection_union_bound hunion hsmall
end Erdos336
end

-- MODULE IntervalLatticeExtension
section
namespace Erdos336
abbrev IntPair := ℤ × ℤ
def intPairLabelHom {G : Type*} [AddCommGroup G] (a d : G) : IntPair →+ G where
  toFun p := p.1 • a + p.2 • d
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel
def intervalStretchHom (V : ℕ) : IntPair →+ IntPair where
  toFun p := ((V : ℤ) * p.1 - p.2, p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext <;> simp; ring
def coordinateSumModHom (V : ℕ) : IntPair →+ ZMod V where
  toFun p := (p.1 + p.2 : ℤ)
  map_zero' := by simp
  map_add' p q := by
    change (((p.1 + q.1) + (p.2 + q.2) : ℤ) : ZMod V) =
      ((p.1 + p.2 : ℤ) : ZMod V) + ((q.1 + q.2 : ℤ) : ZMod V)
    push_cast
    ring
theorem range_intervalStretchHom_eq_ker (V : ℕ) :
    (intervalStretchHom V).range = (coordinateSumModHom V).ker := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change (((V : ℤ) * q.1 - q.2 + q.2 : ℤ) : ZMod V) = 0
    simp
  · intro hp
    change (((p.1 + p.2 : ℤ) : ZMod V) = 0) at hp
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hp
    obtain ⟨j, hj⟩ := hp
    refine ⟨(j, p.2), ?_⟩
    apply Prod.ext
    · dsimp [intervalStretchHom]
      nlinarith
    · rfl
theorem intervalStretchHom_injective {V : ℕ} (hV : 0 < V) :
    Function.Injective (intervalStretchHom V) := by
  intro p q hpq
  have h₁ := congrArg (fun z : IntPair => z.1) hpq
  have h₂ := congrArg (fun z : IntPair => z.2) hpq
  dsimp [intervalStretchHom] at h₁ h₂
  apply Prod.ext
  · nlinarith
  · exact h₂
def stretchedKernel {G : Type*} [AddCommGroup G]
    (f : IntPair →+ G) (V : ℕ) : AddSubgroup IntPair :=
  f.ker.map (intervalStretchHom V)
abbrev IntervalLatticeExtension {G : Type*} [AddCommGroup G]
    (f : IntPair →+ G) (V : ℕ) :=
  IntPair ⧸ stretchedKernel f V
private theorem coordinateSumModHom_surjective (V : ℕ) :
    Function.Surjective (coordinateSumModHom V) := by
  intro z
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective z
  refine ⟨(i, 0), ?_⟩
  simpa [coordinateSumModHom] using hi
theorem card_intervalLatticeExtension
    {G : Type*} [AddCommGroup G] [Finite G]
    (f : IntPair →+ G) {V : ℕ} (hV : 0 < V)
    (hf : Function.Surjective f) :
    Nat.card (IntervalLatticeExtension f V) = V * Nat.card G := by
  let M := intervalStretchHom V
  let L := f.ker
  let K := M.range
  let L' := stretchedKernel f V
  have hMinj : Function.Injective M := intervalStretchHom_injective hV
  have hL' : L' = L.map M := rfl
  have hK : K = (coordinateSumModHom V).ker := by
    exact range_intervalStretchHom_eq_ker V
  have hmaptop : (⊤ : AddSubgroup IntPair).map M = K := by
    ext x
    constructor
    · rintro ⟨z, -, hz⟩
      exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Set.mem_univ z, hz⟩
  have hrel : L'.relIndex K = L.index := by
    rw [hL', ← hmaptop]
    simpa using AddSubgroup.relIndex_map_map_of_injective L ⊤ hMinj
  have hKindex : K.index = V := by
    rw [hK, AddSubgroup.index_ker]
    have hrange : (coordinateSumModHom V).range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr (coordinateSumModHom_surjective V)
    rw [hrange]
    simp [Nat.card_zmod]
  have hLindex : L.index = Nat.card G := by
    dsimp [L]
    rw [AddSubgroup.index_ker]
    have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf
    rw [hrange]
    simp
  have hle : L' ≤ K := by
    rw [hL', ← hmaptop]
    exact AddSubgroup.map_mono le_top
  have hchain := AddSubgroup.relIndex_mul_index hle
  rw [hrel, hKindex, hLindex] at hchain
  calc
    Nat.card (IntervalLatticeExtension f V) = L'.index :=
      (AddSubgroup.index_eq_card L').symm
    _ = V * Nat.card G := by simpa [mul_comm] using hchain.symm
end Erdos336
end

-- MODULE LShapeArithmetic
section
namespace Erdos336
theorem lShape_area_le_third
    {l h w y H n : ℕ}
    (hw : w ≤ l) (hy : y ≤ h)
    (hn : n + w * y = l * h)
    (hd₁ : l + h - w ≤ H + 2)
    (hd₂ : l + h - y ≤ H + 2) :
    3 * n ≤ (H + 2) ^ 2 := by
  let A := l - w
  let B := h - y
  let K := H + 2
  have hl : w + A = l := by
    dsimp [A]
    omega
  have hh : y + B = h := by
    dsimp [B]
    omega
  have hboundA : h + A ≤ K := by
    dsimp [K]
    omega
  have hboundB : l + B ≤ K := by
    dsimp [K]
    omega
  have hnform : n + A * B = l * B + h * A := by
    nlinarith
  have hmulA : h * A + A ^ 2 ≤ K * A := by
    simpa [pow_two, add_mul] using Nat.mul_le_mul_right A hboundA
  have hmulB : l * B + B ^ 2 ≤ K * B := by
    simpa [pow_two, add_mul] using Nat.mul_le_mul_right B hboundB
  have hmass : n + A * B + A ^ 2 + B ^ 2 ≤ K * (A + B) := by
    nlinarith
  have hpolyZ :
      3 * (K : ℤ) * ((A : ℤ) + B) ≤
        (K : ℤ) ^ 2 + 3 * ((A : ℤ) ^ 2 + A * B + (B : ℤ) ^ 2) := by
    nlinarith [sq_nonneg (2 * (K : ℤ) - 3 * A - 3 * B),
      sq_nonneg ((A : ℤ) - B)]
  have hpoly :
      3 * K * (A + B) ≤ K ^ 2 + 3 * (A ^ 2 + A * B + B ^ 2) := by
    exact_mod_cast hpolyZ
  have hthree :
      3 * n + 3 * (A * B + A ^ 2 + B ^ 2) ≤ 3 * K * (A + B) := by
    have := Nat.mul_le_mul_left 3 hmass
    nlinarith
  have hcancel :
      3 * n + 3 * (A * B + A ^ 2 + B ^ 2) ≤
        K ^ 2 + 3 * (A * B + A ^ 2 + B ^ 2) := by
    nlinarith
  have := Nat.le_of_add_le_add_right hcancel
  dsimp [K] at this ⊢
  simpa [add_comm, add_left_comm, add_assoc] using this
end Erdos336
end

-- MODULE TwoGeneratorCanonical
section
namespace Erdos336
variable {G : Type*} [AddCommMonoid G]
def twoGenLabel (a b : G) (p : ℕ × ℕ) : G :=
  p.1 • a + p.2 • b
def RepNoLater (p q : ℕ × ℕ) : Prop :=
  p.1 + p.2 < q.1 + q.2 ∨
    (p.1 + p.2 = q.1 + q.2 ∧ p.1 ≤ q.1)
def IsCanonicalTwoRep (a b : G) (p : ℕ × ℕ) : Prop :=
  ∀ q : ℕ × ℕ, twoGenLabel a b q = twoGenLabel a b p → RepNoLater p q
lemma repNoLater_add_iff (p q d : ℕ × ℕ) :
    RepNoLater (p.1 + d.1, p.2 + d.2) (q.1 + d.1, q.2 + d.2) ↔
      RepNoLater p q := by
  simp only [RepNoLater]
  omega
lemma twoGenLabel_add (a b : G) (p q : ℕ × ℕ) :
    twoGenLabel a b (p.1 + q.1, p.2 + q.2) =
      twoGenLabel a b p + twoGenLabel a b q := by
  simp only [twoGenLabel, add_nsmul]
  ac_rfl
theorem canonicalTwoRep_downward
    (a b : G) {p q : ℕ × ℕ}
    (hp : IsCanonicalTwoRep a b p)
    (hqx : q.1 ≤ p.1) (hqy : q.2 ≤ p.2) :
    IsCanonicalTwoRep a b q := by
  intro r hr
  let d : ℕ × ℕ := (p.1 - q.1, p.2 - q.2)
  let t : ℕ × ℕ := (r.1 + d.1, r.2 + d.2)
  have hqd : (q.1 + d.1, q.2 + d.2) = p := by
    apply Prod.ext <;> dsimp [d] <;> omega
  have htd : t = (r.1 + d.1, r.2 + d.2) := rfl
  have hlabel : twoGenLabel a b t = twoGenLabel a b p := by
    rw [htd, twoGenLabel_add, hr, ← twoGenLabel_add, hqd]
  have hpt : RepNoLater p t := hp t hlabel
  rw [← hqd, htd, repNoLater_add_iff] at hpt
  exact hpt
theorem canonicalTwoRep_unique
    (a b : G) {p q : ℕ × ℕ}
    (hp : IsCanonicalTwoRep a b p)
    (hq : IsCanonicalTwoRep a b q)
    (hlabel : twoGenLabel a b p = twoGenLabel a b q) :
    p = q := by
  have hpq := hp q hlabel.symm
  have hqp := hq p hlabel
  simp only [RepNoLater] at hpq hqp
  apply Prod.ext <;> omega
theorem canonicalFinset_downward
    (a b : G) (s : Finset (ℕ × ℕ))
    (hs : ∀ p : ℕ × ℕ, p ∈ s ↔ IsCanonicalTwoRep a b p)
    {p q : ℕ × ℕ} (hp : p ∈ s)
    (hqx : q.1 ≤ p.1) (hqy : q.2 ≤ p.2) :
    q ∈ s := by
  rw [hs] at hp ⊢
  exact canonicalTwoRep_downward a b hp hqx hqy
end Erdos336
end

-- MODULE TwoGeneratorDiagram
section
namespace Erdos336
variable {G : Type*} [AddCommMonoid G] [DecidableEq G]
omit [DecidableEq G] in
private theorem degreeExists (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) :
    ∃ d : ℕ, ∃ p : ℕ × ℕ,
      p.1 + p.2 = d ∧ twoGenLabel a b p = g := by
  obtain ⟨p, hp⟩ := hgen g
  exact ⟨p.1 + p.2, p, rfl, hp⟩
noncomputable def twoMinDegree (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) : ℕ := by
  classical
  exact Nat.find (degreeExists a b hgen g)
omit [DecidableEq G] in
private theorem twoMinDegree_spec (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) :
    ∃ p : ℕ × ℕ, p.1 + p.2 = twoMinDegree a b hgen g ∧
      twoGenLabel a b p = g := by
  classical
  exact Nat.find_spec (degreeExists a b hgen g)
omit [DecidableEq G] in
private theorem firstExists (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) :
    ∃ x : ℕ, x ≤ twoMinDegree a b hgen g ∧
      twoGenLabel a b (x, twoMinDegree a b hgen g - x) = g := by
  obtain ⟨p, hpd, hplabel⟩ := twoMinDegree_spec a b hgen g
  refine ⟨p.1, by omega, ?_⟩
  have heq : (p.1, twoMinDegree a b hgen g - p.1) = p := by
    apply Prod.ext
    · rfl
    · omega
  rw [heq]
  exact hplabel
noncomputable def twoMinFirst (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) : ℕ := by
  classical
  exact Nat.find (firstExists a b hgen g)
noncomputable def canonicalTwoPair (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) : ℕ × ℕ :=
  let d := twoMinDegree a b hgen g
  let x := twoMinFirst a b hgen g
  (x, d - x)
theorem canonicalTwoPair_spec (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) :
    (canonicalTwoPair a b hgen g).1 + (canonicalTwoPair a b hgen g).2 =
        twoMinDegree a b hgen g ∧
      twoGenLabel a b (canonicalTwoPair a b hgen g) = g := by
  classical
  have hx := Nat.find_spec (firstExists a b hgen g)
  dsimp [canonicalTwoPair, twoMinFirst]
  constructor
  · omega
  · exact hx.2
theorem canonicalTwoPair_isCanonical (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) (g : G) :
    IsCanonicalTwoRep a b (canonicalTwoPair a b hgen g) := by
  classical
  intro q hq
  have hp := canonicalTwoPair_spec a b hgen g
  have hqg : twoGenLabel a b q = g := hq.trans hp.2
  have hdle : twoMinDegree a b hgen g ≤ q.1 + q.2 := by
    apply Nat.find_min' (degreeExists a b hgen g)
    exact ⟨q, rfl, hqg⟩
  by_cases hdlt : twoMinDegree a b hgen g < q.1 + q.2
  · left
    simpa [hp.1] using hdlt
  · right
    have hdeq : q.1 + q.2 = twoMinDegree a b hgen g := by omega
    have hfirstPred : q.1 ≤ twoMinDegree a b hgen g ∧
        twoGenLabel a b (q.1, twoMinDegree a b hgen g - q.1) = g := by
      constructor
      · omega
      · have heq : (q.1, twoMinDegree a b hgen g - q.1) = q := by
          apply Prod.ext
          · rfl
          · omega
        rw [heq]
        exact hqg
    have hxle : twoMinFirst a b hgen g ≤ q.1 := by
      apply Nat.find_min' (firstExists a b hgen g)
      exact hfirstPred
    constructor
    · omega
    · simpa [canonicalTwoPair] using hxle
noncomputable def canonicalTwoDiagram [Fintype G] (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) :
    Finset (ℕ × ℕ) :=
  Finset.univ.image (canonicalTwoPair a b hgen)
theorem card_canonicalTwoDiagram [Fintype G] (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) :
    (canonicalTwoDiagram a b hgen).card = Fintype.card G := by
  classical
  have hinj : Function.Injective (canonicalTwoPair a b hgen) := by
    intro g₁ g₂ heq
    have h₁ := (canonicalTwoPair_spec a b hgen g₁).2
    have h₂ := (canonicalTwoPair_spec a b hgen g₂).2
    rw [heq] at h₁
    exact h₁.symm.trans h₂
  calc
    (canonicalTwoDiagram a b hgen).card =
        (Finset.univ : Finset G).card := by
      exact Finset.card_image_of_injective _ hinj
    _ = Fintype.card G := Finset.card_univ
theorem mem_canonicalTwoDiagram_iff [Fintype G] (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    (p : ℕ × ℕ) :
    p ∈ canonicalTwoDiagram a b hgen ↔ IsCanonicalTwoRep a b p := by
  classical
  constructor
  · intro hp
    rw [canonicalTwoDiagram, Finset.mem_image] at hp
    obtain ⟨g, -, rfl⟩ := hp
    exact canonicalTwoPair_isCanonical a b hgen g
  · intro hp
    rw [canonicalTwoDiagram, Finset.mem_image]
    let g := twoGenLabel a b p
    refine ⟨g, Finset.mem_univ _, ?_⟩
    apply canonicalTwoRep_unique a b (canonicalTwoPair_isCanonical a b hgen g) hp
    exact (canonicalTwoPair_spec a b hgen g).2
theorem canonicalTwoDiagram_degree_le [Fintype G] (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    {H : ℕ}
    (hcover : ∀ g : G, ∃ p : ℕ × ℕ,
      p.1 + p.2 ≤ H ∧ twoGenLabel a b p = g)
    {p : ℕ × ℕ} (hp : p ∈ canonicalTwoDiagram a b hgen) :
    p.1 + p.2 ≤ H := by
  rw [mem_canonicalTwoDiagram_iff] at hp
  obtain ⟨q, hqH, hqlabel⟩ := hcover (twoGenLabel a b p)
  rcases hp q hqlabel with hlt | ⟨heq, -⟩
  · omega
  · omega
theorem canonicalTwoDiagram_downward [Fintype G] (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    {p q : ℕ × ℕ} (hp : p ∈ canonicalTwoDiagram a b hgen)
    (hqx : q.1 ≤ p.1) (hqy : q.2 ≤ p.2) :
    q ∈ canonicalTwoDiagram a b hgen := by
  apply (mem_canonicalTwoDiagram_iff a b hgen q).2
  apply canonicalTwoRep_downward a b
  · exact (mem_canonicalTwoDiagram_iff a b hgen p).1 hp
  · exact hqx
  · exact hqy
end Erdos336
end

-- MODULE LShapeDiagramBound
section
namespace Erdos336
def lShapeFinset (l h w y : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range l ×ˢ Finset.range h) \
    (Finset.Ico (l - w) l ×ˢ Finset.Ico (h - y) h)
@[simp] theorem mem_lShapeFinset {l h w y : ℕ} {p : ℕ × ℕ} :
    p ∈ lShapeFinset l h w y ↔
      p.1 < l ∧ p.2 < h ∧ ¬(l - w ≤ p.1 ∧ h - y ≤ p.2) := by
  simp only [lShapeFinset, Finset.mem_sdiff, Finset.mem_product,
    Finset.mem_range, Finset.mem_Ico]
  tauto
theorem card_lShapeFinset {l h w y : ℕ} (hw : w ≤ l) (hy : y ≤ h) :
    (lShapeFinset l h w y).card = l * h - w * y := by
  have hsub :
      (Finset.Ico (l - w) l ×ˢ Finset.Ico (h - y) h) ⊆
        (Finset.range l ×ˢ Finset.range h) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
    exact ⟨hp.1.2, hp.2.2⟩
  rw [lShapeFinset, Finset.card_sdiff_of_subset hsub]
  simp [Nat.sub_sub_self hw, Nat.sub_sub_self hy]
theorem leftArm_tip_mem_lShape
    {l h w y : ℕ} (hw : w < l) (hy : y < h) :
    (l - w - 1, h - 1) ∈ lShapeFinset l h w y := by
  rw [mem_lShapeFinset]
  constructor
  · omega
  constructor
  · omega
  · omega
theorem bottomArm_tip_mem_lShape
    {l h w y : ℕ} (hw : w < l) (hy : y < h) :
    (l - 1, h - y - 1) ∈ lShapeFinset l h w y := by
  rw [mem_lShapeFinset]
  constructor
  · omega
  constructor
  · omega
  · omega
theorem card_lShape_le_third
    {l h w y H : ℕ} (hw : w < l) (hy : y < h)
    (hdegree : ∀ p ∈ lShapeFinset l h w y, p.1 + p.2 ≤ H) :
    3 * (lShapeFinset l h w y).card ≤ (H + 2) ^ 2 := by
  have hleft := hdegree _ (leftArm_tip_mem_lShape hw hy)
  have hbottom := hdegree _ (bottomArm_tip_mem_lShape hw hy)
  have hd₁ : l + h - w ≤ H + 2 := by omega
  have hd₂ : l + h - y ≤ H + 2 := by omega
  have hcard := card_lShapeFinset (Nat.le_of_lt hw) (Nat.le_of_lt hy)
  apply lShape_area_le_third (Nat.le_of_lt hw) (Nat.le_of_lt hy)
  · rw [hcard]
    apply Nat.sub_add_cancel
    exact Nat.mul_le_mul (Nat.le_of_lt hw) (Nat.le_of_lt hy)
  · exact hd₁
  · exact hd₂
theorem twoGenerator_card_le_third_of_lShape
    {G : Type*} [AddCommMonoid G] [DecidableEq G] [Fintype G]
    (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    {H l h w y : ℕ}
    (hcover : ∀ g : G, ∃ p : ℕ × ℕ,
      p.1 + p.2 ≤ H ∧ twoGenLabel a b p = g)
    (hw : w < l) (hy : y < h)
    (hshape : canonicalTwoDiagram a b hgen = lShapeFinset l h w y) :
    3 * Fintype.card G ≤ (H + 2) ^ 2 := by
  rw [← card_canonicalTwoDiagram a b hgen, hshape]
  apply card_lShape_le_third hw hy
  intro p hp
  apply canonicalTwoDiagram_degree_le a b hgen hcover
  simpa [hshape] using hp
end Erdos336
end

-- MODULE TwoGeneratorLShape
section
namespace Erdos336
def IsInnerCorner (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∉ s ∧ 0 < p.1 ∧ 0 < p.2 ∧
    (p.1 - 1, p.2) ∈ s ∧ (p.1, p.2 - 1) ∈ s
private lemma twoGenLabel_pred_fst
    {G : Type*} [AddCommMonoid G] (a b : G)
    {x y : ℕ} (hx : 0 < x) :
    twoGenLabel a b (x, y) = twoGenLabel a b (x - 1, y) + a := by
  simp only [twoGenLabel]
  have hxs : x - 1 + 1 = x := by omega
  conv_lhs => rw [← hxs, add_nsmul]
  simp
  ac_rfl
private lemma twoGenLabel_pred_snd
    {G : Type*} [AddCommMonoid G] (a b : G)
    {x y : ℕ} (hy : 0 < y) :
    twoGenLabel a b (x, y) = twoGenLabel a b (x, y - 1) + b := by
  simp only [twoGenLabel]
  have hys : y - 1 + 1 = y := by omega
  conv_lhs => rw [← hys, add_nsmul]
  simp
  ac_rfl
theorem innerCorner_label_zero
    {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    {q : ℕ × ℕ}
    (hq : IsInnerCorner (canonicalTwoDiagram a b hgen) q) :
    twoGenLabel a b q = 0 := by
  let r := canonicalTwoPair a b hgen (twoGenLabel a b q)
  have hrs : r ∈ canonicalTwoDiagram a b hgen := by
    apply (mem_canonicalTwoDiagram_iff a b hgen r).2
    exact canonicalTwoPair_isCanonical a b hgen _
  have hrlabel : twoGenLabel a b r = twoGenLabel a b q :=
    (canonicalTwoPair_spec a b hgen _).2
  have hrx : r.1 = 0 := by
    by_contra hrxne
    have hrxpos : 0 < r.1 := Nat.pos_of_ne_zero hrxne
    have hrpred : (r.1 - 1, r.2) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen hrs (by omega) (by omega)
    have hlabelPred :
        twoGenLabel a b (r.1 - 1, r.2) =
          twoGenLabel a b (q.1 - 1, q.2) := by
      apply add_right_cancel (b := a)
      rw [← twoGenLabel_pred_fst a b hrxpos,
        ← twoGenLabel_pred_fst a b hq.2.1, hrlabel]
    have heqPred := canonicalTwoRep_unique a b
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hrpred)
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hq.2.2.2.1)
      hlabelPred
    have heqs : r.1 - 1 = q.1 - 1 ∧ r.2 = q.2 := by
      simpa only [Prod.mk.injEq] using heqPred
    have heq₁ := heqs.1
    have heq₂ := heqs.2
    have hqxpos : 0 < q.1 := hq.2.1
    have hrq : r = q := by
      apply Prod.ext
      · omega
      · exact heq₂
    exact hq.1 (hrq ▸ hrs)
  have hry : r.2 = 0 := by
    by_contra hryne
    have hrypos : 0 < r.2 := Nat.pos_of_ne_zero hryne
    have hrpred : (r.1, r.2 - 1) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen hrs (by omega) (by omega)
    have hlabelPred :
        twoGenLabel a b (r.1, r.2 - 1) =
          twoGenLabel a b (q.1, q.2 - 1) := by
      apply add_right_cancel (b := b)
      rw [← twoGenLabel_pred_snd a b hrypos,
        ← twoGenLabel_pred_snd a b hq.2.2.1, hrlabel]
    have heqPred := canonicalTwoRep_unique a b
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hrpred)
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hq.2.2.2.2)
      hlabelPred
    have heqs : r.1 = q.1 ∧ r.2 - 1 = q.2 - 1 := by
      simpa only [Prod.mk.injEq] using heqPred
    have heq₁ := heqs.1
    have heq₂ := heqs.2
    have hqypos : 0 < q.2 := hq.2.2.1
    have hrq : r = q := by
      apply Prod.ext
      · exact heq₁
      · omega
    exact hq.1 (hrq ▸ hrs)
  rw [← hrlabel]
  simp [twoGenLabel, hrx, hry]
theorem innerCorner_unique
    {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g)
    {q t : ℕ × ℕ}
    (hq : IsInnerCorner (canonicalTwoDiagram a b hgen) q)
    (ht : IsInnerCorner (canonicalTwoDiagram a b hgen) t) :
    q = t := by
  have hqlabel := innerCorner_label_zero a b hgen hq
  have htlabel := innerCorner_label_zero a b hgen ht
  by_contra hne
  have hxne : q.1 ≠ t.1 := by
    intro hxeq
    have haxis : twoGenLabel a b (0, q.2) = twoGenLabel a b (0, t.2) := by
      simp only [twoGenLabel, zero_nsmul, zero_add]
      have hfull : q.1 • a + q.2 • b = t.1 • a + t.2 • b := by
        simpa [twoGenLabel] using hqlabel.trans htlabel.symm
      rw [hxeq] at hfull
      exact add_left_cancel hfull
    have hqs : (0, q.2) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen hq.2.2.2.1 (by omega) (by omega)
    have hts : (0, t.2) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen ht.2.2.2.1 (by omega) (by omega)
    have heq := canonicalTwoRep_unique a b
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hqs)
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hts) haxis
    have heqs : (0 : ℕ) = 0 ∧ q.2 = t.2 := by
      simpa only [Prod.mk.injEq] using heq
    apply hne
    exact Prod.ext hxeq heqs.2
  have oriented_contra : ∀ {q t : ℕ × ℕ},
      IsInnerCorner (canonicalTwoDiagram a b hgen) q →
      IsInnerCorner (canonicalTwoDiagram a b hgen) t →
      q.1 < t.1 → False := by
    intro q t hq ht hxt
    have hqlabel := innerCorner_label_zero a b hgen hq
    have htlabel := innerCorner_label_zero a b hgen ht
    have hyt : t.2 < q.2 := by
      by_contra hnot
      have hy : q.2 ≤ t.2 := by omega
      have hqmem : q ∈ canonicalTwoDiagram a b hgen :=
        canonicalTwoDiagram_downward a b hgen ht.2.2.2.1 (by omega) (by omega)
      exact hq.1 hqmem
    let dx := t.1 - q.1
    let dy := q.2 - t.2
    have hdx : 0 < dx := by dsimp [dx]; omega
    have hdy : 0 < dy := by dsimp [dy]; omega
    have haxisLabel :
        twoGenLabel a b (dx, 0) = twoGenLabel a b (0, dy) := by
      simp only [twoGenLabel, zero_nsmul, add_zero, zero_add]
      have hraw : t.1 • a + t.2 • b = q.1 • a + q.2 • b := by
        simpa [twoGenLabel] using htlabel.trans hqlabel.symm
      have htx : q.1 + dx = t.1 := by dsimp [dx]; omega
      have hqy : t.2 + dy = q.2 := by dsimp [dy]; omega
      rw [← htx, add_nsmul, ← hqy, add_nsmul] at hraw
      have hcommon : q.1 • a + t.2 • b + dx • a =
          q.1 • a + t.2 • b + dy • b := by
        simpa [add_assoc, add_comm, add_left_comm] using hraw
      exact add_left_cancel hcommon
    have hqxpos : 0 < q.1 := hq.2.1
    have htypos : 0 < t.2 := ht.2.2.1
    have hdxmem : (dx, 0) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen ht.2.2.2.1
        (by dsimp [dx]; omega) (Nat.zero_le _)
    have hdymem : (0, dy) ∈ canonicalTwoDiagram a b hgen :=
      canonicalTwoDiagram_downward a b hgen hq.2.2.2.2
        (Nat.zero_le _) (by dsimp [dy]; omega)
    have heq := canonicalTwoRep_unique a b
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hdxmem)
      ((mem_canonicalTwoDiagram_iff a b hgen _).1 hdymem) haxisLabel
    have heqs : dx = 0 ∧ (0 : ℕ) = dy := by
      simpa only [Prod.mk.injEq] using heq
    omega
  rcases lt_or_gt_of_ne hxne with hxt | htx
  · exact (oriented_contra hq ht hxt).elim
  · exact (oriented_contra ht hq htx).elim
private theorem exists_fst_axis_exit (s : Finset (ℕ × ℕ)) :
    ∃ n : ℕ, (n, 0) ∉ s := by
  let n := s.sup fun p => p.1
  refine ⟨n + 1, ?_⟩
  intro hm
  have hle : n + 1 ≤ n := by
    dsimp [n]
    exact Finset.le_sup (f := fun p : ℕ × ℕ => p.1) hm
  omega
private theorem exists_snd_axis_exit (s : Finset (ℕ × ℕ)) :
    ∃ n : ℕ, (0, n) ∉ s := by
  let n := s.sup fun p => p.2
  refine ⟨n + 1, ?_⟩
  intro hm
  have hle : n + 1 ≤ n := by
    dsimp [n]
    exact Finset.le_sup (f := fun p : ℕ × ℕ => p.2) hm
  omega
noncomputable def firstFstAxisExit (s : Finset (ℕ × ℕ)) : ℕ := by
  classical
  exact Nat.find (exists_fst_axis_exit s)
noncomputable def firstSndAxisExit (s : Finset (ℕ × ℕ)) : ℕ := by
  classical
  exact Nat.find (exists_snd_axis_exit s)
private theorem fstAxisExit_not_mem (s : Finset (ℕ × ℕ)) :
    (firstFstAxisExit s, 0) ∉ s := by
  classical
  exact Nat.find_spec (exists_fst_axis_exit s)
private theorem sndAxisExit_not_mem (s : Finset (ℕ × ℕ)) :
    (0, firstSndAxisExit s) ∉ s := by
  classical
  exact Nat.find_spec (exists_snd_axis_exit s)
private theorem fstAxis_mem_before (s : Finset (ℕ × ℕ))
    {i : ℕ} (hi : i < firstFstAxisExit s) : (i, 0) ∈ s := by
  classical
  by_contra hnot
  exact Nat.find_min (exists_fst_axis_exit s) hi hnot
private theorem sndAxis_mem_before (s : Finset (ℕ × ℕ))
    {j : ℕ} (hj : j < firstSndAxisExit s) : (0, j) ∈ s := by
  classical
  by_contra hnot
  exact Nat.find_min (exists_snd_axis_exit s) hj hnot
theorem exists_innerCorner_below
    (s : Finset (ℕ × ℕ))
    (hdown : ∀ {p q : ℕ × ℕ}, p ∈ s → q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ s)
    {p : ℕ × ℕ} (hpx : (p.1, 0) ∈ s) (hpy : (0, p.2) ∈ s)
    (hp : p ∉ s) :
    ∃ q : ℕ × ℕ, IsInnerCorner s q ∧ q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by
  induction hsum : p.1 + p.2 using Nat.strong_induction_on generalizing p with
  | h n ih =>
      have hpxpos : 0 < p.1 := by
        by_contra hz
        have peq : p = (0, p.2) := by apply Prod.ext <;> omega
        exact hp (peq ▸ hpy)
      have hpypos : 0 < p.2 := by
        by_contra hz
        have peq : p = (p.1, 0) := by apply Prod.ext <;> omega
        exact hp (peq ▸ hpx)
      by_cases hleft : (p.1 - 1, p.2) ∈ s
      · by_cases hbelow : (p.1, p.2 - 1) ∈ s
        · exact ⟨p, ⟨hp, hpxpos, hpypos, hleft, hbelow⟩, le_rfl, le_rfl⟩
        · have haxisY : (0, p.2 - 1) ∈ s :=
            hdown hpy (by omega) (by omega)
          obtain ⟨q, hq, hqx, hqy⟩ := ih (p.1 + (p.2 - 1)) (by omega)
            (p := (p.1, p.2 - 1)) (by simpa using hpx) haxisY hbelow rfl
          exact ⟨q, hq, hqx, by omega⟩
      · have haxisX : (p.1 - 1, 0) ∈ s :=
          hdown hpx (by omega) (by omega)
        obtain ⟨q, hq, hqx, hqy⟩ := ih ((p.1 - 1) + p.2) (by omega)
          (p := (p.1 - 1, p.2)) haxisX (by simpa using hpy) hleft rfl
        exact ⟨q, hq, by omega, hqy⟩
theorem zero_mem_canonicalTwoDiagram
    {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) :
    (0, 0) ∈ canonicalTwoDiagram a b hgen := by
  apply (mem_canonicalTwoDiagram_iff a b hgen _).2
  intro q _
  simp only [RepNoLater]
  by_cases hq : q.1 + q.2 = 0
  · right
    omega
  · left
    omega
theorem canonicalTwoDiagram_isLShape
    {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (a b : G)
    (hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g) :
    ∃ l h w y : ℕ, w < l ∧ y < h ∧
      canonicalTwoDiagram a b hgen = lShapeFinset l h w y := by
  classical
  let s := canonicalTwoDiagram a b hgen
  let l := firstFstAxisExit s
  let h := firstSndAxisExit s
  have hzero : (0, 0) ∈ s := zero_mem_canonicalTwoDiagram a b hgen
  have hlpos : 0 < l := by
    by_contra hz
    have hleq : l = 0 := by omega
    have hm : (l, 0) ∈ s := by simpa [hleq] using hzero
    exact fstAxisExit_not_mem s hm
  have hhpos : 0 < h := by
    by_contra hz
    have hheq : h = 0 := by omega
    have hm : (0, h) ∈ s := by simpa [hheq] using hzero
    exact sndAxisExit_not_mem s hm
  have hdown : ∀ {p q : ℕ × ℕ}, p ∈ s → q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ s := by
    intro p q hp hqx hqy
    exact canonicalTwoDiagram_downward a b hgen hp hqx hqy
  have hbound : ∀ {p : ℕ × ℕ}, p ∈ s → p.1 < l ∧ p.2 < h := by
    intro p hp
    constructor
    · by_contra hnot
      have hexit : (l, 0) ∈ s := hdown hp (by omega) (by omega)
      exact fstAxisExit_not_mem s hexit
    · by_contra hnot
      have hexit : (0, h) ∈ s := hdown hp (by omega) (by omega)
      exact sndAxisExit_not_mem s hexit
  by_cases hc : ∃ q : ℕ × ℕ, IsInnerCorner s q
  · obtain ⟨q, hq⟩ := hc
    have hqxl : q.1 < l := (hbound hq.2.2.2.2).1
    have hqyh : q.2 < h := (hbound hq.2.2.2.1).2
    let w := l - q.1
    let y := h - q.2
    have hqxpos : 0 < q.1 := hq.2.1
    have hqypos : 0 < q.2 := hq.2.2.1
    have hwl : w < l := by dsimp [w]; omega
    have hyh : y < h := by dsimp [y]; omega
    refine ⟨l, h, w, y, hwl, hyh, ?_⟩
    ext p
    rw [mem_lShapeFinset]
    have hlw : l - w = q.1 := by
      dsimp [w]
      exact Nat.sub_sub_self (Nat.le_of_lt hqxl)
    have hhy : h - y = q.2 := by
      dsimp [y]
      exact Nat.sub_sub_self (Nat.le_of_lt hqyh)
    rw [hlw, hhy]
    constructor
    · intro hp
      have hb := hbound hp
      refine ⟨hb.1, hb.2, ?_⟩
      rintro ⟨hqx, hqy⟩
      exact hq.1 (hdown hp hqx hqy)
    · rintro ⟨hpl, hph, hnq⟩
      by_contra hp
      have hpx : (p.1, 0) ∈ s := fstAxis_mem_before s hpl
      have hpy : (0, p.2) ∈ s := sndAxis_mem_before s hph
      obtain ⟨r, hr, hrx, hry⟩ := exists_innerCorner_below s hdown hpx hpy hp
      have hrq : r = q := innerCorner_unique a b hgen hr hq
      apply hnq
      simpa [hrq] using And.intro hrx hry
  · refine ⟨l, h, 0, 0, hlpos, hhpos, ?_⟩
    ext p
    rw [mem_lShapeFinset]
    constructor
    · intro hp
      have hb := hbound hp
      exact ⟨hb.1, hb.2, by omega⟩
    · rintro ⟨hpl, hph, -⟩
      by_contra hp
      have hpx : (p.1, 0) ∈ s := fstAxis_mem_before s hpl
      have hpy : (0, p.2) ∈ s := sndAxis_mem_before s hph
      obtain ⟨q, hq, -, -⟩ := exists_innerCorner_below s hdown hpx hpy hp
      exact hc ⟨q, hq⟩
theorem twoGenerator_card_le_third
    {G : Type*} [AddCommGroup G] [Fintype G]
    (a b : G) {H : ℕ}
    (hcover : ∀ g : G, ∃ p : ℕ × ℕ,
      p.1 + p.2 ≤ H ∧ twoGenLabel a b p = g) :
    3 * Fintype.card G ≤ (H + 2) ^ 2 := by
  classical
  let hgen : ∀ g : G, ∃ p : ℕ × ℕ, twoGenLabel a b p = g :=
    fun g => let ⟨p, _, hp⟩ := hcover g; ⟨p, hp⟩
  obtain ⟨l, h, w, y, hw, hy, hshape⟩ :=
    canonicalTwoDiagram_isLShape a b hgen
  exact twoGenerator_card_le_third_of_lShape a b hgen hcover hw hy hshape
end Erdos336
end

-- MODULE IntervalAggregateBound
section
namespace Erdos336
def IntervalAggregateCover {G : Type*} [AddCommGroup G]
    (f : IntPair →+ G) (V H : ℕ) : Prop :=
  ∀ g : G, ∃ j k : ℕ, j ≤ H ∧ k ≤ V * j ∧
    f ((j : ℤ), (k : ℤ)) = g
private theorem intervalAggregate_surjective
    {G : Type*} [AddCommGroup G]
    (f : IntPair →+ G) {V H : ℕ}
    (hcover : IntervalAggregateCover f V H) :
    Function.Surjective f := by
  intro g
  obtain ⟨j, k, -, -, hjk⟩ := hcover g
  exact ⟨((j : ℤ), (k : ℤ)), hjk⟩
private theorem quotient_twoGenLabel
    (L : AddSubgroup IntPair) (x y : ℕ) :
    twoGenLabel
      ((QuotientAddGroup.mk' L) (1, 0))
      ((QuotientAddGroup.mk' L) (0, 1)) (x, y) =
      (QuotientAddGroup.mk' L) ((x : ℤ), (y : ℤ)) := by
  simp only [twoGenLabel]
  rw [← (QuotientAddGroup.mk' L).map_nsmul x (1, 0),
    ← (QuotientAddGroup.mk' L).map_nsmul y (0, 1), ← map_add]
  apply congrArg (QuotientAddGroup.mk' L)
  apply Prod.ext <;> simp
theorem intervalExtension_twoGenerator_cover
    {G : Type*} [AddCommGroup G]
    (f : IntPair →+ G) {V H : ℕ} (hV : 0 < V)
    (hcover : IntervalAggregateCover f V H) :
    let L' := stretchedKernel f V
    let E := IntervalLatticeExtension f V
    ∀ z : E, ∃ p : ℕ × ℕ,
      p.1 + p.2 ≤ V * (H + 1) ∧
      twoGenLabel
        ((QuotientAddGroup.mk' L') (1, 0))
        ((QuotientAddGroup.mk' L') (0, 1)) p = z := by
  dsimp only
  intro z
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  let s : ℤ := u.1 + u.2
  let t : ℤ := s % (V : ℤ)
  let T : ℕ := t.toNat
  let j : ℤ := s / (V : ℤ)
  have hVZ : (V : ℤ) ≠ 0 := by omega
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact Int.emod_nonneg _ hVZ
  have htV : t < (V : ℤ) := by
    dsimp [t]
    simpa using Int.emod_lt s hVZ
  have hTcast : (T : ℤ) = t := by
    exact Int.toNat_of_nonneg ht0
  have hTV : T < V := by omega
  have hdecomp : (V : ℤ) * j + t = s := by
    dsimp [j, t]
    nlinarith [Int.ediv_mul_add_emod s (V : ℤ)]
  let g := f (j, u.2)
  obtain ⟨J, K, hJ, hK, hJK⟩ := hcover g
  let X : ℕ := T + V * J - K
  have hK' : K ≤ T + V * J := le_trans hK (Nat.le_add_left _ _)
  have hXK : X + K = T + V * J := by
    dsimp [X]
    omega
  refine ⟨(X, K), ?_, ?_⟩
  · rw [hXK]
    nlinarith
  · rw [quotient_twoGenLabel]
    apply (QuotientAddGroup.eq_iff_sub_mem).2
    let q : IntPair := ((J : ℤ) - j, (K : ℤ) - u.2)
    have hqker : q ∈ f.ker := by
      change f q = 0
      have hqeq : q = ((J : ℤ), (K : ℤ)) - (j, u.2) := by
        apply Prod.ext <;> rfl
      rw [hqeq, map_sub, hJK]
      exact sub_self _
    refine ⟨q, hqker, ?_⟩
    apply Prod.ext
    · dsimp [q, intervalStretchHom, X]
      rw [Int.natCast_sub hK']
      push_cast
      dsimp [s] at hdecomp
      nlinarith
    · rfl
theorem intervalAggregate_card_bound
    {G : Type*} [AddCommGroup G] [Finite G]
    (f : IntPair →+ G) {V H : ℕ} (hV : 0 < V)
    (hcover : IntervalAggregateCover f V H) :
    3 * (V * Nat.card G) ≤ (V * (H + 1) + 2) ^ 2 := by
  classical
  have hf := intervalAggregate_surjective f hcover
  let L' := stretchedKernel f V
  let E := IntervalLatticeExtension f V
  have hcard := card_intervalLatticeExtension f hV hf
  have hindex : L'.index ≠ 0 := by
    rw [AddSubgroup.index_eq_card, hcard]
    exact Nat.mul_ne_zero (Nat.ne_of_gt hV) Nat.card_pos.ne'
  let : Fintype E := AddSubgroup.fintypeOfIndexNeZero hindex
  let e₁ : E := (QuotientAddGroup.mk' L') (1, 0)
  let e₂ : E := (QuotientAddGroup.mk' L') (0, 1)
  have htwo : ∀ z : E, ∃ p : ℕ × ℕ,
      p.1 + p.2 ≤ V * (H + 1) ∧ twoGenLabel e₁ e₂ p = z := by
    simpa [E, L', e₁, e₂] using intervalExtension_twoGenerator_cover f hV hcover
  have hbound := twoGenerator_card_le_third e₁ e₂ htwo
  have hcardF : Fintype.card E = V * Nat.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  simpa [hcardF] using hbound
end Erdos336
end

-- MODULE CyclicFiberSmoothing
section
namespace Erdos336
lemma GroupRepExactly.add
    {G : Type*} [AddCommGroup G] {A : Set G} {k l : ℕ} {x y : G}
    (hx : GroupRepExactly A k x) (hy : GroupRepExactly A l y) :
    GroupRepExactly A (k + l) (x + y) := by
  obtain ⟨xs, hxslen, hxsmem, hxssum⟩ := hx
  obtain ⟨ys, hyslen, hysmem, hyssum⟩ := hy
  refine ⟨xs ++ ys, by simp [hxslen, hyslen], ?_, by simp [hxssum, hyssum]⟩
  intro z hz
  simp only [List.mem_append] at hz
  exact hz.elim (hxsmem z) (hysmem z)
lemma groupRepExactly_replicate
    {G : Type*} [AddCommGroup G] {A : Set G} {x : G}
    (hx : x ∈ A) (k : ℕ) : GroupRepExactly A k (k • x) := by
  refine ⟨List.replicate k x, by simp, ?_, by simp⟩
  intro z hz
  have hzx : z = x := (List.mem_replicate.mp hz).2
  simpa [hzx] using hx
theorem cyclic_full_fiber_endpoint_smoothing
    {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 0 < m)
    (π : G →+ ZMod m) {A : Set G} {β : ZMod m}
    {p q : G} {M L t k : ℕ}
    (hp : p ∈ A) (hq : q ∈ A)
    (hstep : π q = π p + (L : ZMod m))
    (hcore : ∀ s : ℕ, s ≤ M → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly A t y)
    (hwidth : m - 1 ≤ k * L + M) (hLM : L ≤ M) :
    ∀ y : G, GroupRepExactly A (t + k) y := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro y
  let z : ZMod m := π y - β - k • π p
  let u : ℕ := z.val
  have hu_lt : u < m := ZMod.val_lt z
  have hu_width : u ≤ k * L + M := by omega
  obtain ⟨j, s, hjk, hsM, hujs⟩ :=
    exists_endpoint_core_decomposition hLM hu_width
  let endpoint : G := (k - j) • p + j • q
  have hcastu : (u : ZMod m) = z := ZMod.natCast_zmod_val z
  have hu_cast : (u : ZMod m) = j • (L : ZMod m) + (s : ZMod m) := by
    rw [hujs]
    push_cast
    simp
  have hπendpoint : π endpoint = k • π p + j • (L : ZMod m) := by
    dsimp [endpoint]
    simp only [map_add, map_nsmul, hstep]
    rw [nsmul_add]
    have hsub : (k - j) + j = k := Nat.sub_add_cancel hjk
    rw [← add_assoc, ← add_nsmul, hsub]
  have hzEq : j • (L : ZMod m) + (s : ZMod m) =
      π y - β - k • π p := by
    rw [← hu_cast, hcastu]
  have hyEq : π y = β + k • π p +
      (j • (L : ZMod m) + (s : ZMod m)) := by
    rw [hzEq]
    abel
  have hresidue : π (y - endpoint) = β + (s : ZMod m) := by
    rw [map_sub, hπendpoint, hyEq]
    abel
  have hcoreRep := hcore s hsM (y - endpoint) hresidue
  have hpRep := groupRepExactly_replicate hp (k - j)
  have hqRep := groupRepExactly_replicate hq j
  have hendpointRep : GroupRepExactly A k endpoint := by
    have hadd := hpRep.add hqRep
    simpa [endpoint, Nat.sub_add_cancel hjk] using hadd
  have htotal := hcoreRep.add hendpointRep
  simpa using htotal
end Erdos336
end

-- MODULE RankOneEndgame
section
namespace Erdos336
def rankOneCoverCost (H : ℕ) : ℕ :=
  ((H + 1) ^ 2 + 3 * H + 2) / 3
lemma rankOneCoverCost_ceiling (H : ℕ) :
    (H + 1) ^ 2 + 3 * H ≤ 3 * rankOneCoverCost H := by
  dsimp [rankOneCoverCost]
  omega
theorem full_coverage_of_rankOne_core_and_interval_bound
    {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 0 < m)
    (π : G →+ ZMod m) {A : Set G} {β : ZMod m}
    {p q : G} {M L t H : ℕ}
    (hp : p ∈ A) (hq : q ∈ A)
    (hstep : π q = π p + (L : ZMod m))
    (hcore : ∀ s : ℕ, s ≤ M → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly A t y)
    (hLM : L ≤ M) (hLpos : 0 < L)
    (hinterval : 3 * m ≤ L * (H + 1) ^ 2 + 3 * H) :
    ∀ y : G,
      GroupRepExactly A (t + rankOneCoverCost H) y := by
  have hceil := rankOneCoverCost_ceiling H
  have hscaled : 3 * m ≤ 3 * (rankOneCoverCost H * L) := by
    calc
      3 * m ≤ L * (H + 1) ^ 2 + 3 * H := hinterval
      _ ≤ L * ((H + 1) ^ 2 + 3 * H) := by
        nlinarith
      _ ≤ L * (3 * rankOneCoverCost H) :=
        Nat.mul_le_mul_left L hceil
      _ = 3 * (rankOneCoverCost H * L) := by ring
  have hmKL : m ≤ rankOneCoverCost H * L := by omega
  have hwidth : m - 1 ≤ rankOneCoverCost H * L + M := by omega
  exact cyclic_full_fiber_endpoint_smoothing hm π hp hq hstep hcore
    hwidth hLM
theorem rankOneCoverCost_bound (H : ℕ) :
    3 * rankOneCoverCost H ≤ H ^ 2 + 5 * H + 5 := by
  have hd := Nat.mul_div_le ((H + 1) ^ 2 + 3 * H + 2) 3
  dsimp [rankOneCoverCost]
  calc
    3 * (((H + 1) ^ 2 + 3 * H + 2) / 3) ≤
        (H + 1) ^ 2 + 3 * H + 2 := hd
    _ ≤ H ^ 2 + 5 * H + 5 := by nlinarith
end Erdos336
end

-- MODULE RankOneExtensionEndgame
section
namespace Erdos336
def extensionRankOneCost (H : ℕ) : ℕ := ((H + 3) ^ 2 + 2) / 3
lemma extensionRankOneCost_ceiling (H : ℕ) :
    (H + 3) ^ 2 ≤ 3 * extensionRankOneCost H := by
  dsimp [extensionRankOneCost]
  omega
theorem extensionRankOneCost_bound (H : ℕ) :
    3 * extensionRankOneCost H ≤ H ^ 2 + 6 * H + 11 := by
  have hd := Nat.mul_div_le ((H + 3) ^ 2 + 2) 3
  dsimp [extensionRankOneCost]
  nlinarith
theorem full_coverage_of_rankOne_core_and_extension_bound
    {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 0 < m)
    (π : G →+ ZMod m) {A : Set G} {β : ZMod m}
    {p q : G} {M L t H : ℕ}
    (hp : p ∈ A) (hq : q ∈ A)
    (hstep : π q = π p + (L : ZMod m))
    (hcore : ∀ s : ℕ, s ≤ M → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly A t y)
    (hLM : L ≤ M) (hLpos : 0 < L)
    (hinterval : 3 * m ≤ L * (H + 1) ^ 2 + 4 * (H + 1) + 4) :
    ∀ y : G,
      GroupRepExactly A (t + extensionRankOneCost H) y := by
  have hceil := extensionRankOneCost_ceiling H
  have herr :
      L * (H + 1) ^ 2 + 4 * (H + 1) + 4 ≤ L * (H + 3) ^ 2 := by
    nlinarith
  have hscaled : 3 * m ≤ 3 * (extensionRankOneCost H * L) := by
    calc
      3 * m ≤ L * (H + 1) ^ 2 + 4 * (H + 1) + 4 := hinterval
      _ ≤ L * (H + 3) ^ 2 := herr
      _ ≤ L * (3 * extensionRankOneCost H) :=
        Nat.mul_le_mul_left L hceil
      _ = 3 * (extensionRankOneCost H * L) := by ring
  have hmKL : m ≤ extensionRankOneCost H * L := by omega
  have hwidth : m - 1 ≤ extensionRankOneCost H * L + M := by omega
  exact cyclic_full_fiber_endpoint_smoothing hm π hp hq hstep hcore
    hwidth hLM
lemma exists_projected_interval_count
    {G : Type*} [AddCommGroup G]
    {m : ℕ} (π : G →+ ZMod m) (A : Set G)
    (α : ZMod m) (L : ℕ)
    (houter : ∀ x ∈ A, ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m))
    (xs : List G) (hxs : ∀ x ∈ xs, x ∈ A) :
    ∃ K : ℕ, K ≤ L * xs.length ∧
      π xs.sum = xs.length • α + (K : ZMod m) := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
      have hxA := hxs x (by simp)
      obtain ⟨k, hk, hx⟩ := houter x hxA
      have htail : ∀ z ∈ xs, z ∈ A := by
        intro z hz
        exact hxs z (by simp [hz])
      obtain ⟨K, hK, hsum⟩ := ih htail
      refine ⟨k + K, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simp only [List.sum_cons, map_add, hx, hsum, List.length_cons,
          Nat.cast_add, add_nsmul, one_nsmul]
        ring
theorem intervalAggregateCover_of_outer_interval
    {G : Type*} [AddCommGroup G]
    {m : ℕ} (π : G →+ ZMod m) (hπ : Function.Surjective π)
    {A : Set G} (α : ZMod m) {L H : ℕ}
    (houter : ∀ x ∈ A, ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m))
    (hweak : ∀ y : G, GroupRepAtMost A H y) :
    IntervalAggregateCover (intPairLabelHom α 1) L H := by
  intro z
  obtain ⟨y, hy⟩ := hπ z
  obtain ⟨j, hj, xs, hlen, hxmem, hxsum⟩ := hweak y
  obtain ⟨K, hK, hproj⟩ :=
    exists_projected_interval_count π A α L houter xs hxmem
  refine ⟨j, K, hj, ?_, ?_⟩
  · simpa [hlen] using hK
  · dsimp [intPairLabelHom]
    rw [← hy, ← hxsum, hproj, hlen]
    norm_cast
    simp
theorem full_coverage_of_outer_interval_and_core
    {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 0 < m)
    (π : G →+ ZMod m) (hπ : Function.Surjective π)
    {A : Set G} {α β : ZMod m}
    {p q : G} {M L t H : ℕ}
    (hweak : ∀ y : G, GroupRepAtMost A H y)
    (houter : ∀ x ∈ A, ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m))
    (hp : p ∈ A) (hq : q ∈ A)
    (hstep : π q = π p + (L : ZMod m))
    (hcore : ∀ s : ℕ, s ≤ M → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly A t y)
    (hLM : L ≤ M) (hLpos : 0 < L) :
    ∀ y : G,
      GroupRepExactly A (t + extensionRankOneCost H) y := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hagg := intervalAggregateCover_of_outer_interval π hπ α houter hweak
  have hcard := intervalAggregate_card_bound
    (intPairLabelHom α 1) hLpos hagg
  have hinterval :
      3 * m ≤ L * (H + 1) ^ 2 + 4 * (H + 1) + 4 := by
    have hmul :
        L * (3 * m) ≤ L * (L * (H + 1) ^ 2 + 4 * (H + 1) + 4) := by
      calc
        L * (3 * m) = 3 * (L * m) := by ring
        _ ≤ (L * (H + 1) + 2) ^ 2 := by
          simpa [Nat.card_zmod, mul_comm, mul_left_comm, mul_assoc] using hcard
        _ ≤ L * (L * (H + 1) ^ 2 + 4 * (H + 1) + 4) := by
          nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hLpos
  exact full_coverage_of_rankOne_core_and_extension_bound hm π hp hq hstep
    hcore hLM hLpos hinterval
end Erdos336
end

-- MODULE FiniteRemovalNormalization
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
lemma sum_filter_ne_zero (xs : List G) :
    (xs.filter fun x => x != 0).sum = xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      by_cases hx : x = 0
      · simp [hx, ih]
      · simp [hx, ih]
omit [DecidableEq G] in
theorem groupRepAtMost_union_zero_iff
    {B : Set G} {h : ℕ} {y : G} :
    GroupRepAtMost (B ∪ {0}) h y ↔ GroupRepAtMost B h y := by
  classical
  constructor
  · rintro ⟨j, hjh, xs, hlen, hxmem, hxsum⟩
    let ys := xs.filter fun x => x != 0
    refine ⟨ys.length, ?_, ys, rfl, ?_, ?_⟩
    · exact le_trans (List.length_filter_le _ _) (by simpa [hlen] using hjh)
    · intro z hz
      have hz' := List.mem_of_mem_filter hz
      have hzne : z ≠ 0 := by
        simpa using (List.mem_filter.mp hz).2
      rcases hxmem z hz' with hzB | hz0
      · exact hzB
      · exact (hzne (Set.mem_singleton_iff.mp hz0)).elim
    · simp [ys, hxsum]
  · rintro ⟨j, hjh, xs, hlen, hxmem, hxsum⟩
    exact ⟨j, hjh, xs, hlen, fun z hz => Or.inl (hxmem z hz), hxsum⟩
omit [DecidableEq G] in
theorem all_atMost_shift_of_exact_parent
    {A : Set G} {x : G} {h : ℕ}
    (hparent : ∀ y : G, GroupRepExactly (A ∪ {x}) h y) :
    ∀ y : G, GroupRepAtMost (ShiftToZero A x) h y := by
  classical
  have hxparent : x ∈ A ∪ {x} := Or.inr rfl
  have hweakParent : ∀ y : G,
      GroupRepAtMost (ShiftToZero (A ∪ {x}) x) h y :=
    (all_exact_iff_all_shifted_atMost hxparent h).mp hparent
  intro y
  apply groupRepAtMost_union_zero_iff.mp
  have hset : ShiftToZero (A ∪ {x}) x = ShiftToZero A x ∪ {0} := by
    ext z
    simp only [ShiftToZero, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hz
      rcases hz with hzA | hzx
      · exact Or.inl hzA
      · right
        apply add_right_cancel (b := x)
        simpa using hzx
    · intro hz
      rcases hz with hzA | rfl
      · exact Or.inl hzA
      · exact Or.inr (by simp)
  rw [← hset]
  exact hweakParent y
omit [DecidableEq G] in
theorem all_exact_shift_iff
    {A : Set G} {x : G} (k : ℕ) :
    (∀ y : G, GroupRepExactly A k y) ↔
      ∀ y : G, GroupRepExactly (ShiftToZero A x) k y := by
  constructor
  · intro h y
    simpa using (groupRepExactly_shift_iff.mp (h (y + k • x)) :
      GroupRepExactly (ShiftToZero A x) k ((y + k • x) - k • x))
  · intro h y
    apply groupRepExactly_shift_iff.mpr
    simpa using h (y - k • x)
def CyclicWeakStrongBound (h M : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ B : Set (ZMod N),
    (∀ y : ZMod N, GroupRepAtMost B h y) →
    (∃ q : ℕ, ∀ y : ZMod N, GroupRepExactly B q y) →
    ∀ y : ZMod N, GroupRepExactly B M y
theorem cyclicRemovalBound_of_weakStrongBound
    {h M : ℕ} (H : CyclicWeakStrongBound h M) :
    CyclicRemovalBound h M := by
  intro N hN A x hzero hparent hexact
  let B : Set (ZMod N) := ShiftToZero A x
  have hweak : ∀ y : ZMod N, GroupRepAtMost B h y :=
    all_atMost_shift_of_exact_parent hparent
  obtain ⟨q, hq⟩ := hexact
  have hqB : ∀ y : ZMod N, GroupRepExactly B q y :=
    (all_exact_shift_iff q).mp hq
  have hMB := H N hN B hweak ⟨q, hqB⟩
  exact (all_exact_shift_iff M).mpr hMB
end Erdos336
end

-- MODULE NonemptyFiniteRemoval
section
namespace Erdos336
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
def CyclicWeakStrongBoundNE (h M : ℕ) : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ B : Set (ZMod N),
    B.Nonempty →
    (∀ y : ZMod N, GroupRepAtMost B h y) →
    (∃ q : ℕ, ∀ y : ZMod N, GroupRepExactly B q y) →
    ∀ y : ZMod N, GroupRepExactly B M y
omit [DecidableEq G] in
lemma shiftToZero_nonempty_of_zero_mem {A : Set G} {x : G}
    (hzero : 0 ∈ A) :
    (ShiftToZero A x).Nonempty := by
  refine ⟨-x, ?_⟩
  simpa [ShiftToZero] using hzero
theorem cyclicRemovalBound_of_weakStrongBoundNE
    {h M : ℕ} (H : CyclicWeakStrongBoundNE h M) :
    CyclicRemovalBound h M := by
  intro N hN A x hzero hparent hexact
  let B : Set (ZMod N) := ShiftToZero A x
  have hBne : B.Nonempty := shiftToZero_nonempty_of_zero_mem hzero
  have hweak : ∀ y : ZMod N, GroupRepAtMost B h y :=
    all_atMost_shift_of_exact_parent hparent
  obtain ⟨q, hq⟩ := hexact
  have hqB : ∀ y : ZMod N, GroupRepExactly B q y :=
    (all_exact_shift_iff q).mp hq
  have hMB := H N hN B hBne hweak ⟨q, hqB⟩
  exact (all_exact_shift_iff M).mpr hMB
end Erdos336
end

-- MODULE ConditionalRankDenseEndgame
section
namespace Erdos336
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
def RankDenseCertificate (C : Set G) (t : ℕ) : Prop :=
  let S := ExactPower C t
  Fintype.card G < 30000 * S.ncard ∨
  ∃ (m : ℕ) (_hm : 0 < m) (π : G →+ ZMod m), Function.Surjective π ∧
    ∃ (α : ZMod m) (L V : ℕ),
      15 ≤ L ∧
      (∀ x ∈ S, ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m)) ∧
      (∀ z : ZMod m, (homFiberFinset π z).card ≤ V) ∧
      4 * L * V < 5 * S.ncard ∧
      ∃ (α₀ : ZMod m) (L₀ : ℕ) (p q : G),
        0 < L₀ ∧ L₀ ≤ L ∧
        (∀ x ∈ C, ∃ k : ℕ, k ≤ L₀ ∧ π x = α₀ + (k : ZMod m)) ∧
        p ∈ C ∧ q ∈ C ∧ π q = π p + (L₀ : ZMod m)
omit [Fintype G] [DecidableEq G] in
theorem exactPower_exactPower (A : Set G) (t k : ℕ) :
    ExactPower (ExactPower A t) k = ExactPower A (k * t) := by
  simp only [exactPower_eq_nsmul, smul_smul]
omit [Fintype G] [DecidableEq G] in
theorem all_exact_mono_of_zero {A : Set G} (hzero : 0 ∈ A)
    {q M : ℕ} (hqM : q ≤ M)
    (hq : ∀ y : G, GroupRepExactly A q y) :
    ∀ y : G, GroupRepExactly A M y := by
  intro y
  exact exactPower_mono_of_zero hzero hqM (hq y)
omit [DecidableEq G] in
theorem exact_cover_of_rank_certificate
    {B : Set G} {b : G} (_hb : b ∈ B)
    {h t : ℕ} (hweak : ∀ y : G, GroupRepAtMost B h y)
    (hrank :
      ∃ (m : ℕ) (_hm : 0 < m) (π : G →+ ZMod m), Function.Surjective π ∧
        ∃ (α : ZMod m) (L V : ℕ),
          15 ≤ L ∧
          (∀ x ∈ ExactPower (ShiftToZero B b) t,
            ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m)) ∧
          (∀ z : ZMod m, (homFiberFinset π z).card ≤ V) ∧
          4 * L * V < 5 * (ExactPower (ShiftToZero B b) t).ncard ∧
          ∃ (α₀ : ZMod m) (L₀ : ℕ) (p q : G),
            0 < L₀ ∧ L₀ ≤ L ∧
            (∀ x ∈ ShiftToZero B b,
              ∃ k : ℕ, k ≤ L₀ ∧ π x = α₀ + (k : ZMod m)) ∧
            p ∈ ShiftToZero B b ∧ q ∈ ShiftToZero B b ∧
            π q = π p + (L₀ : ZMod m)) :
    ∀ y : G,
      GroupRepExactly B (2 * t + extensionRankOneCost h) y := by
  classical
  obtain ⟨m, hm, π, hπ, α, L, V, hL, houterS, hfiber, hdense,
    α₀, L₀, p, q, hL₀, hL₀L, houterC, hp, hq, hpq⟩ := hrank
  let C : Set G := ShiftToZero B b
  let S : Set G := ExactPower C t
  let β : ZMod m := α + α + (L - L / 2 : ℕ)
  have hcoreS : ∀ s : ℕ, s ≤ L → ∀ y : G,
      π y = β + (s : ZMod m) → GroupRepExactly S 2 y := by
    simpa [C, S, β] using dense_outer_interval_gives_full_fiber_core
      π hL houterS hfiber hdense
  let αB : ZMod m := α₀ + π b
  let βB : ZMod m := β + (2 * t) • π b
  let pB : G := p + b
  let qB : G := q + b
  have hpB : pB ∈ B := by
    simpa [pB, C, ShiftToZero] using hp
  have hqB : qB ∈ B := by
    simpa [qB, C, ShiftToZero] using hq
  have hstepB : π qB = π pB + (L₀ : ZMod m) := by
    dsimp [pB, qB]
    simp only [map_add]
    rw [hpq]
    abel
  have houterB : ∀ x ∈ B, ∃ k : ℕ, k ≤ L₀ ∧
      π x = αB + (k : ZMod m) := by
    intro x hx
    have hxC : x - b ∈ C := by simpa [C, ShiftToZero]
    obtain ⟨k, hk, hxk⟩ := houterC (x - b) hxC
    refine ⟨k, hk, ?_⟩
    dsimp [αB]
    calc
      π x = π (x - b) + π b := by rw [map_sub]; abel
      _ = (α₀ + (k : ZMod m)) + π b := by rw [hxk]
      _ = α₀ + π b + (k : ZMod m) := by abel
  have hcoreB : ∀ s : ℕ, s ≤ L → ∀ y : G,
      π y = βB + (s : ZMod m) → GroupRepExactly B (2 * t) y := by
    intro s hs y hy
    have hproj : π (y - (2 * t) • b) = β + (s : ZMod m) := by
      rw [map_sub, map_nsmul, hy]
      dsimp [βB]
      abel
    have hS := hcoreS s hs (y - (2 * t) • b) hproj
    have hC : GroupRepExactly C (2 * t) (y - (2 * t) • b) := by
      change y - (2 * t) • b ∈ ExactPower C (2 * t)
      rw [← exactPower_exactPower C t 2]
      change y - (2 * t) • b ∈ ExactPower S 2
      change y - (2 * t) • b ∈ ExactPower S 2 at hS
      simpa [Nat.mul_comm] using hS
    apply groupRepExactly_shift_iff.mpr
    simpa [C] using hC
  exact full_coverage_of_outer_interval_and_core hm π hπ hweak houterB
    hpB hqB hstepB hcoreB hL₀L hL₀
omit [DecidableEq G] in
theorem exact_cover_of_rankDenseCertificate
    {B : Set G} {b : G} (hb : b ∈ B)
    {h t T : ℕ} (ht : 0 < t) (htT : t ≤ T)
    (hweak : ∀ y : G, GroupRepAtMost B h y)
    (hexact : ∃ q : ℕ, ∀ y : G, GroupRepExactly B q y)
    (hcert : RankDenseCertificate (ShiftToZero B b) t) :
    ∀ y : G,
      GroupRepExactly B (2 ^ 26 * T + extensionRankOneCost h) y := by
  classical
  let C : Set G := ShiftToZero B b
  have hzeroC : 0 ∈ C := zero_mem_shiftToZero hb
  obtain ⟨q, hq⟩ := hexact
  have hqC : ∀ y : G, GroupRepExactly C q y :=
    (all_exact_shift_iff q).mp hq
  have hprimitiveC : ∃ q : ℕ, ExactPower C q = Set.univ := by
    refine ⟨q, ?_⟩
    ext y
    simp only [Set.mem_univ, iff_true]
    exact hqC y
  let M : ℕ := 2 ^ 26 * T + extensionRankOneCost h
  have htarget : ∀ y : G, GroupRepExactly C M y := by
    rcases hcert with hdense | hrank
    · obtain ⟨u, hu, huU, hfull⟩ :=
        dense_highPower_saturates hzeroC hprimitiveC ht hdense
      have hqfull : ∀ y : G, GroupRepExactly C (u * t) y := by
        intro y
        change y ∈ ExactPower C (u * t)
        rw [hfull]
        trivial
      apply all_exact_mono_of_zero hzeroC
        (q := u * t) (M := M)
      · have huT : u * t ≤ 2 ^ 26 * T := Nat.mul_le_mul huU htT
        dsimp [M]
        omega
      · exact hqfull
    · have hrankB :
          ∃ (m : ℕ) (_hm : 0 < m) (π : G →+ ZMod m), Function.Surjective π ∧
            ∃ (α : ZMod m) (L V : ℕ),
              15 ≤ L ∧
              (∀ x ∈ ExactPower (ShiftToZero B b) t,
                ∃ k : ℕ, k ≤ L ∧ π x = α + (k : ZMod m)) ∧
              (∀ z : ZMod m, (homFiberFinset π z).card ≤ V) ∧
              4 * L * V < 5 * (ExactPower (ShiftToZero B b) t).ncard ∧
              ∃ (α₀ : ZMod m) (L₀ : ℕ) (p q : G),
                0 < L₀ ∧ L₀ ≤ L ∧
                (∀ x ∈ ShiftToZero B b,
                  ∃ k : ℕ, k ≤ L₀ ∧ π x = α₀ + (k : ZMod m)) ∧
                p ∈ ShiftToZero B b ∧ q ∈ ShiftToZero B b ∧
                π q = π p + (L₀ : ZMod m) := by
          simpa [C] using hrank
      have hrankFull := exact_cover_of_rank_certificate hb hweak hrankB
      have hrankC : ∀ y : G,
          GroupRepExactly C (2 * t + extensionRankOneCost h) y :=
        (all_exact_shift_iff (2 * t + extensionRankOneCost h)).mp hrankFull
      apply all_exact_mono_of_zero hzeroC
        (q := 2 * t + extensionRankOneCost h) (M := M)
      · have htwo : 2 * t ≤ 2 ^ 26 * T := by
          have htwoPow : 2 ≤ 2 ^ 26 := by norm_num
          exact le_trans (Nat.mul_le_mul_left 2 htT)
            (Nat.mul_le_mul_right T htwoPow)
        dsimp [M]
        omega
      · exact hrankC
  exact (all_exact_shift_iff M).mpr htarget
end Erdos336
end

-- MODULE ConditionalFiniteStructure
section
namespace Erdos336
def HasHighPowerRankDenseStructure : Prop :=
  ∀ (N : ℕ) (hN : 0 < N),
    let _ : NeZero N := ⟨Nat.ne_of_gt hN⟩
    ∀ (C : Set (ZMod N)) (t : ℕ),
      15 ≤ t → 0 ∈ C →
      (∃ q : ℕ, ExactPower C q = Set.univ) →
      4 * (ExactPower C (2 * t)).ncard <
        9 * (ExactPower C t).ncard →
      RankDenseCertificate C t
theorem cyclicWeakStrongBoundNE_of_structure_block
    (hstruct : HasHighPowerRankDenseStructure)
    {h K : ℕ} (hh : 15 ≤ h) (hK : 0 < K)
    (hblock : h + 1 < 128 ^ K) :
    CyclicWeakStrongBoundNE h
      (2 ^ 26 * (h * 64 ^ K) + extensionRankOneCost h) := by
  intro N hN B hBne hweak hexact
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨i, hi, hiscale, hdoub⟩ :=
    exists_small_doubling_before_block_scale hb hweak hK hblock
  let C : Set (ZMod N) := ShiftToZero B b
  let t : ℕ := 2 ^ i * h
  let T : ℕ := h * 64 ^ K
  have ht : 0 < t := by dsimp [t]; positivity
  have ht15 : 15 ≤ t := by
    dsimp [t]
    calc
      15 ≤ h := hh
      _ ≤ 2 ^ i * h := by
        exact Nat.le_mul_of_pos_left h (by positivity)
  have htT : t ≤ T := by
    dsimp [t, T]
    have hiweak : 2 ^ i ≤ 2 ^ (i + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hipow : 2 ^ i ≤ 64 ^ K := le_trans hiweak hiscale
    nlinarith [Nat.zero_le h]
  have hzeroC : 0 ∈ C := zero_mem_shiftToZero hb
  obtain ⟨q, hq⟩ := hexact
  have hqC : ∀ y : ZMod N, GroupRepExactly C q y :=
    (all_exact_shift_iff q).mp hq
  have hprimitiveC : ∃ q : ℕ, ExactPower C q = Set.univ := by
    refine ⟨q, ?_⟩
    ext y
    simp only [Set.mem_univ, iff_true]
    exact hqC y
  have hdoub' : 4 * (ExactPower C (2 * t)).ncard <
      9 * (ExactPower C t).ncard := by
    simpa [C, t, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using hdoub
  have hcert : RankDenseCertificate C t :=
    hstruct N hN C t ht15 hzeroC hprimitiveC hdoub'
  simpa [T] using exact_cover_of_rankDenseCertificate
    hb ht htT hweak ⟨q, hq⟩ hcert
theorem cyclicRemovalBound_of_structure_block
    (hstruct : HasHighPowerRankDenseStructure)
    {h K : ℕ} (hh : 15 ≤ h) (hK : 0 < K)
    (hblock : h + 1 < 128 ^ K) :
    CyclicRemovalBound h
      (2 ^ 26 * (h * 64 ^ K) + extensionRankOneCost h) :=
  cyclicRemovalBound_of_weakStrongBoundNE
    (cyclicWeakStrongBoundNE_of_structure_block hstruct hh hK hblock)
end Erdos336
end

-- MODULE BlockScaleAsymptotic
section
namespace Erdos336
open Filter Topology
def removalBlockIndex (h : ℕ) : ℕ := Nat.log 128 (h + 1) + 1
def structuralRemovalCost (h : ℕ) : ℕ :=
  2 ^ 26 * (h * 64 ^ removalBlockIndex h) + extensionRankOneCost h
lemma removalBlockIndex_pos (h : ℕ) : 0 < removalBlockIndex h := by
  dsimp [removalBlockIndex]
  omega
lemma removalBlockIndex_covers (h : ℕ) :
    h + 1 < 128 ^ removalBlockIndex h := by
  simpa [removalBlockIndex, Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (b := 128) (by omega) (h + 1))
lemma tendsto_log128_succ :
    Tendsto (fun h : ℕ => Nat.log 128 (h + 1)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (128 ^ k)] with h hh
  calc
    k = Nat.log 128 (128 ^ k) := by rw [Nat.log_pow (by omega)]
    _ ≤ Nat.log 128 (h + 1) :=
      Nat.log_monotone (le_trans hh (Nat.le_add_right h 1))
lemma blockMultiplier_ratio_bound {h : ℕ} (hh : 1 ≤ h) :
    ((64 ^ removalBlockIndex h : ℕ) : ℝ) / (h : ℝ) ≤
      128 * ((1 / 2 : ℝ) ^ (Nat.log 128 (h + 1))) := by
  let n := Nat.log 128 (h + 1)
  have hpow : 128 ^ n ≤ h + 1 := by
    exact Nat.pow_log_le_self 128 (by omega)
  have hh2 : h + 1 ≤ 2 * h := by omega
  have hdenNat : 128 ^ n ≤ 2 * h := le_trans hpow hh2
  have hden : ((128 ^ n : ℕ) : ℝ) ≤ 2 * (h : ℝ) := by
    exact_mod_cast hdenNat
  have hhR : (0 : ℝ) < h := by positivity
  have hpR : (0 : ℝ) < (128 : ℝ) ^ n := by positivity
  change (((64 ^ (n + 1) : ℕ) : ℝ) / (h : ℝ) ≤
    128 * ((1 / 2 : ℝ) ^ n))
  push_cast at hden ⊢
  rw [pow_succ]
  have hratio : (64 : ℝ) ^ n / (128 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
    rw [← div_pow]
    norm_num
  rw [← hratio]
  rw [show 128 * ((64 : ℝ) ^ n / (128 : ℝ) ^ n) =
      (128 * (64 : ℝ) ^ n) / (128 : ℝ) ^ n by ring]
  apply (div_le_div_iff₀ hhR hpR).2
  have hmul := mul_le_mul_of_nonneg_left hden
    (show (0 : ℝ) ≤ (64 : ℝ) ^ n by positivity)
  nlinarith
lemma tendsto_blockMultiplier_ratio_zero :
    Tendsto (fun h : ℕ => ((64 ^ removalBlockIndex h : ℕ) : ℝ) / (h : ℝ))
      atTop (𝓝 0) := by
  have hgeom : Tendsto
      (fun h : ℕ => 128 * ((1 / 2 : ℝ) ^ (Nat.log 128 (h + 1))))
      atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hc := hp.comp tendsto_log128_succ
    simpa using (tendsto_const_nhds.mul hc :
      Tendsto (fun h : ℕ => 128 * ((1 / 2 : ℝ) ^ Nat.log 128 (h + 1)))
        atTop (𝓝 (128 * 0)))
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hgeom
  · filter_upwards with h
    positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    exact blockMultiplier_ratio_bound hh
lemma tendsto_structural_overhead_zero :
    Tendsto
      (fun h : ℕ =>
        ((2 ^ 26 * (h * 64 ^ removalBlockIndex h) : ℕ) : ℝ) /
          (h : ℝ) ^ 2)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => ((2 ^ 26 : ℕ) : ℝ)) atTop
      (𝓝 ((2 ^ 26 : ℕ) : ℝ)) := tendsto_const_nhds
  have hm := hc.mul tendsto_blockMultiplier_ratio_zero
  have hm0 : Tendsto
      (fun h : ℕ => ((2 ^ 26 : ℕ) : ℝ) *
        (((64 ^ removalBlockIndex h : ℕ) : ℝ) / (h : ℝ)))
      atTop (𝓝 0) := by simpa using hm
  apply hm0.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  have hhR : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
lemma tendsto_extensionRankOneCost_third :
    Tendsto (fun h : ℕ => (extensionRankOneCost h : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  let lower : ℕ → ℝ := fun h => (1 / 3 : ℝ)
  let upper : ℕ → ℝ := fun h =>
    (1 / 3 : ℝ) + 2 / (h : ℝ) + (11 / 3 : ℝ) / (h : ℝ) ^ 2
  have hinv : Tendsto (fun h : ℕ => (1 : ℝ) / (h : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hinv2 : Tendsto (fun h : ℕ => (1 : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 0) := by
    simpa [div_pow] using hinv.pow 2
  have hlower : Tendsto lower atTop (𝓝 (1 / 3 : ℝ)) := tendsto_const_nhds
  have hupper : Tendsto upper atTop (𝓝 (1 / 3 : ℝ)) := by
    have hconst2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
      tendsto_const_nhds
    have hconst11 : Tendsto (fun _ : ℕ => (11 / 3 : ℝ)) atTop
        (𝓝 (11 / 3 : ℝ)) := tendsto_const_nhds
    have htwo : Tendsto (fun h : ℕ => (2 : ℝ) * (1 / (h : ℝ)))
        atTop (𝓝 0) := by simpa using hconst2.mul hinv
    have heleven : Tendsto
        (fun h : ℕ => (11 / 3 : ℝ) * (1 / (h : ℝ) ^ 2))
        atTop (𝓝 0) := by simpa using hconst11.mul hinv2
    simpa [upper, div_eq_mul_inv] using
      (tendsto_const_nhds.add htwo).add heleven
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hceil := extensionRankOneCost_ceiling h
    have hhpos : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
    apply (le_div_iff₀ hhpos).2
    have hnat : h ^ 2 ≤ 3 * extensionRankOneCost h :=
      le_trans (Nat.pow_le_pow_left (Nat.le_add_right h 3) 2) hceil
    have hreal : (h : ℝ) ^ 2 ≤ 3 * extensionRankOneCost h := by
      exact_mod_cast hnat
    dsimp [lower]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hbound := extensionRankOneCost_bound h
    have hhpos : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
    apply (div_le_iff₀ hhpos).2
    have hboundR : (3 : ℝ) * extensionRankOneCost h ≤
        (h : ℝ) ^ 2 + 6 * h + 11 := by exact_mod_cast hbound
    have hhne : (h : ℝ) ≠ 0 := by positivity
    have hident : upper h * (h : ℝ) ^ 2 =
        (h : ℝ) ^ 2 / 3 + 2 * h + 11 / 3 := by
      dsimp [upper]
      field_simp
    rw [hident]
    nlinarith
theorem tendsto_structuralRemovalCost_third :
    Tendsto (fun h : ℕ => (structuralRemovalCost h : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hs := tendsto_structural_overhead_zero.add
    tendsto_extensionRankOneCost_third
  have hs' : Tendsto
      (fun h : ℕ =>
        ((2 ^ 26 * (h * 64 ^ removalBlockIndex h) : ℕ) : ℝ) / (h : ℝ) ^ 2 +
          (extensionRankOneCost h : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by simpa using hs
  apply hs'.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  dsimp [structuralRemovalCost]
  push_cast
  have hhR : (h : ℝ) ≠ 0 := by positivity
  field_simp
theorem eventually_cyclicRemovalBound_structuralCost
    (hstruct : HasHighPowerRankDenseStructure) :
    ∀ᶠ h : ℕ in atTop, CyclicRemovalBound h (structuralRemovalCost h) := by
  filter_upwards [eventually_ge_atTop 15] with h hh
  simpa [structuralRemovalCost] using
    cyclicRemovalBound_of_structure_block hstruct hh
      (removalBlockIndex_pos h) (removalBlockIndex_covers h)
end Erdos336
end

-- MODULE EventualConditionalFinal
section
namespace Erdos336
open Filter Topology
def HasEventualCyclicRemovalUpperThird : Prop :=
  ∃ M : ℕ → ℕ,
    (∀ᶠ h : ℕ in atTop, CyclicRemovalBound h (M h)) ∧
    Tendsto (fun h : ℕ => (M h : ℝ) / (h : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ))
theorem extremal_upper_of_one_cyclic_bound
    {H : ℕ → ℕ} (hH : IsExtremalFunction H)
    {r M : ℕ} (hr : 2 ≤ r)
    (hM : CyclicRemovalBound (r + 1) M) :
    H r ≤ M + 4 * r + r := by
  obtain ⟨A, hatMost, horder⟩ := (hH r hr).1
  obtain ⟨b, hbA⟩ := eventuallyAtMost_nonempty hatMost
  let D : Set ℤ := TranslateNatSet A b
  have hzeroD : (0 : ℤ) ∈ D := zero_mem_translateNatSet hbA
  have hparent : EventuallyWithOneExtra D (-(b : ℤ)) r :=
    eventuallyWithOneExtra_translate hatMost
  have hexactD : EventuallyExactlyZ D (H r) :=
    eventuallyExactlyZ_translate horder.1
  have hboundD : EventuallyExactlyZ D (M + 4 * r + r) :=
    eventuallyExactlyZ_of_cyclic_bound_auto_patch hzeroD hparent hexactD hM
  have hboundA : EventuallyExactly A (M + 4 * r + r) :=
    eventuallyExactly_of_eventuallyExactlyZ_translate hboundD
  by_contra hnot
  have hlt : M + 4 * r + r < H r := Nat.lt_of_not_ge hnot
  exact horder.2 _ hlt hboundA
theorem problem336_of_eventual_cyclicRemovalUpperThird
    (hfinite : HasEventualCyclicRemovalUpperThird) :
    HasProblem336Value (1 / 3 : ℝ) := by
  obtain ⟨M, hMev, hMtend⟩ := hfinite
  have hexists : ∃ H : ℕ → ℕ, IsExtremalFunction H :=
    exists_extremalFunction_of_eventual_cyclicRemovalBound hMev
  refine ⟨hexists, ?_⟩
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 hMev
  intro H hH
  let lower : ℕ → ℝ := fun r =>
    ((3 * (r / 3) ^ 2 + 4 * (r / 3) : ℕ) : ℝ) / (r : ℝ) ^ 2
  let upper : ℕ → ℝ := fun r =>
    ((M (r + 1) + 4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2
  have hlower : Tendsto lower atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa [lower] using tendsto_floor_thirds_lower_expression
  have hMshift : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    exact (tendsto_add_atTop_iff_nat 1).2 hMtend
  have hinv : Tendsto (fun r : ℕ => (1 : ℝ) / (r : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have hratio : Tendsto
      (fun r : ℕ => (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    have hbase : Tendsto
        (fun r : ℕ => ((r + 1 : ℕ) : ℝ) / (r : ℝ))
        atTop (𝓝 1) := by
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      have h : Tendsto (fun r : ℕ => (1 : ℝ) + 1 / (r : ℝ))
          atTop (𝓝 1) := by simpa using hone.add hinv
      apply h.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
      push_cast
      field_simp
    simpa using hbase.pow 2
  have hmain : Tendsto
      (fun r : ℕ => (M (r + 1) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    have hp : Tendsto
        (fun r : ℕ =>
          ((M (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2) *
            (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hMshift.mul hratio
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    have hrR : (r : ℝ) ≠ 0 := by positivity
    have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlinear : Tendsto
      (fun r : ℕ => ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hfive : Tendsto (fun _ : ℕ => (5 : ℝ)) atTop (𝓝 5) :=
      tendsto_const_nhds
    have h : Tendsto (fun r : ℕ => (5 : ℝ) * (1 / (r : ℝ)))
        atTop (𝓝 0) := by simpa using hfive.mul hinv
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    push_cast
    field_simp
    ring
  have hupper : Tendsto upper atTop (𝓝 (1 / 3 : ℝ)) := by
    have hs : Tendsto
        (fun r : ℕ =>
          (M (r + 1) : ℝ) / (r : ℝ) ^ 2 +
            ((4 * r + r : ℕ) : ℝ) / (r : ℝ) ^ 2)
        atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa using hmain.add hlinear
    apply hs.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr0
    dsimp [upper]
    push_cast
    have hrR : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlower_le : ∀ᶠ r : ℕ in atTop,
      lower r ≤ (H r : ℝ) / (r : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 3] with r hr3
    have hpoint := extremal_lower_bound_floor_thirds hH hr3
    dsimp [lower]
    gcongr
  have hle_upper : ∀ᶠ r : ℕ in atTop,
      (H r : ℝ) / (r : ℝ) ^ 2 ≤ upper r := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop a]
      with r hr2 hra
    have hMr : CyclicRemovalBound (r + 1) (M (r + 1)) :=
      ha (r + 1) (by omega)
    have hpoint := extremal_upper_of_one_cyclic_bound hH hr2 hMr
    dsimp [upper]
    gcongr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    hlower hupper hlower_le hle_upper
theorem problem336_of_highPowerRankDenseStructure
    (hstruct : HasHighPowerRankDenseStructure) :
    HasProblem336Value (1 / 3 : ℝ) := by
  apply problem336_of_eventual_cyclicRemovalUpperThird
  exact ⟨structuralRemovalCost,
    eventually_cyclicRemovalBound_structuralCost hstruct,
    tendsto_structuralRemovalCost_third⟩
end Erdos336
end

namespace Erdos336

/-- OPEN CORE (the only gap): the eventual cyclic removal bound with normalized value one third. In the
plby/lean-proofs port this is what the modules after EventualConditionalFinal establish. -/
theorem eventualCyclicRemovalUpperThird : HasEventualCyclicRemovalUpperThird := by
  sorry

theorem problem336 : HasProblem336Value (1 / 3 : ℝ) :=
  problem336_of_eventual_cyclicRemovalUpperThird eventualCyclicRemovalUpperThird

end Erdos336

namespace OMA.E336Bridge

theorem rep_iff (A : Set ℕ) (k n : ℕ) :
    OMA.S_erdos_336.IsSumOfExactly A k n ↔ Erdos336.RepresentsExactly A k n := by
  constructor
  · rintro ⟨s, hc, hm, hs⟩
    refine ⟨s.toList, ?_, ?_, ?_⟩
    · rw [Multiset.length_toList]; exact hc
    · intro x hx; exact hm x (Multiset.mem_toList.mp hx)
    · rw [Multiset.sum_toList]; exact hs
  · rintro ⟨xs, hl, hm, hs⟩
    refine ⟨(xs : Multiset ℕ), ?_, ?_, ?_⟩
    · rw [Multiset.coe_card]; exact hl
    · intro a ha; exact hm a (Multiset.mem_coe.mp ha)
    · rw [Multiset.sum_coe]; exact hs

theorem exact_iff (A : Set ℕ) (k : ℕ) :
    OMA.S_erdos_336.HasExactSums A k ↔ Erdos336.EventuallyExactly A k := by
  unfold OMA.S_erdos_336.HasExactSums Erdos336.EventuallyExactly
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (rep_iff A k n).mp (hN n hn)⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => (rep_iff A k n).mpr (hN n hn)⟩

theorem atMost_iff (A : Set ℕ) (r : ℕ) :
    OMA.S_erdos_336.IsBasisOfOrder A r ↔ Erdos336.EventuallyAtMost A r := by
  unfold OMA.S_erdos_336.IsBasisOfOrder Erdos336.EventuallyAtMost
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hrep⟩ := hN n hn
    exact ⟨j, hj, (rep_iff A j n).mp hrep⟩
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, hj, hrep⟩ := hN n hn
    exact ⟨j, hj, (rep_iff A j n).mpr hrep⟩

theorem set_eq (r : ℕ) :
    {k | ∃ A : Set ℕ, OMA.S_erdos_336.IsBasisOfOrder A r ∧
        (∃ m, OMA.S_erdos_336.HasExactSums A m) ∧ OMA.S_erdos_336.exactOrder A = k}
      = {k | Erdos336.Admissible r k} := by
  ext k
  show (∃ A : Set ℕ, OMA.S_erdos_336.IsBasisOfOrder A r ∧
        (∃ m, OMA.S_erdos_336.HasExactSums A m) ∧ OMA.S_erdos_336.exactOrder A = k)
      ↔ Erdos336.Admissible r k
  constructor
  · rintro ⟨A, hA, ⟨m, hm⟩, hk⟩
    have hmem : OMA.S_erdos_336.HasExactSums A (OMA.S_erdos_336.exactOrder A) :=
      Nat.sInf_mem (s := {k | OMA.S_erdos_336.HasExactSums A k}) ⟨m, hm⟩
    refine ⟨A, (atMost_iff A r).mp hA, ?_, ?_⟩
    · rw [hk] at hmem
      exact (exact_iff A k).mp hmem
    · intro j hj hjE
      have hjS : OMA.S_erdos_336.HasExactSums A j := (exact_iff A j).mpr hjE
      have hle : OMA.S_erdos_336.exactOrder A ≤ j :=
        Nat.sInf_le (s := {k | OMA.S_erdos_336.HasExactSums A k}) hjS
      omega
  · rintro ⟨A, hA, hkE, hmin⟩
    have hkS : OMA.S_erdos_336.HasExactSums A k := (exact_iff A k).mpr hkE
    refine ⟨A, (atMost_iff A r).mpr hA, ⟨k, hkS⟩, ?_⟩
    have hle : OMA.S_erdos_336.exactOrder A ≤ k :=
      Nat.sInf_le (s := {k | OMA.S_erdos_336.HasExactSums A k}) hkS
    have hmem : OMA.S_erdos_336.HasExactSums A (OMA.S_erdos_336.exactOrder A) :=
      Nat.sInf_mem (s := {k | OMA.S_erdos_336.HasExactSums A k}) ⟨k, hkS⟩
    rcases Nat.lt_or_ge (OMA.S_erdos_336.exactOrder A) k with hlt | hge
    · exact absurd ((exact_iff A _).mp hmem) (hmin _ hlt)
    · exact le_antisymm hle hge

theorem h_eq (H : ℕ → ℕ) (hH : Erdos336.IsExtremalFunction H) (r : ℕ) (hr : 2 ≤ r) :
    OMA.S_erdos_336.h r = H r := by
  have hg : IsGreatest {k | Erdos336.Admissible r k} (H r) :=
    ⟨(hH r hr).1, fun k hk => (hH r hr).2 k hk⟩
  have hs : OMA.S_erdos_336.h r = sSup {k | Erdos336.Admissible r k} := by
    unfold OMA.S_erdos_336.h
    rw [set_eq r]
  rw [hs]
  exact hg.csSup_eq

end OMA.E336Bridge

theorem OMA.solution : type_of% @OMA.S_erdos_336.main := by
  obtain ⟨⟨H, hH⟩, hlim⟩ := Erdos336.problem336
  have hT := hlim H hH
  refine hT.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with r hr
  rw [OMA.E336Bridge.h_eq H hH r hr]
