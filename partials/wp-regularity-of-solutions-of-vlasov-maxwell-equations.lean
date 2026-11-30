/-
CREDIT:
The reduction chain inlined below (namespaces OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1 ...)
and the inlined step proofs (namespaces OMAProof.Leaf_*) are copied from the merged files of
https://github.com/lefttosolve2/open-math-agents (reductions/ and proofs/ of
wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1 ...), credit @my-other-github-account, which are a
physical finite-prefix adaptation (SI units, finitely many species) of OpenAI, openai/math commit
3344da59991ed94f9ba711217b29c1d760badfa6, paper: Global classical solutions of the three-dimensional
relativistic Vlasov-Maxwell system (September 23, 2026), repo path lean/OAI/Analysis/VlasovMaxwell,
license Apache-2.0 (http://www.apache.org/licenses/LICENSE-2.0). The files were modified here: licence
headers shortened to this notice, imports removed, step theorems renamed.
Adapted from upstream/sibling, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H2.R1.H2.lean, license contestant work (credit the author).
-/

import OMAStatements.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations


/-! ## Reduction R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
lemma time_slab_mem_nhdsWithin {X : Type*} [TopologicalSpace X]
    {p : ℝ × X} {H : ℝ} (hp : p.1<H) :
    {z : ℝ × X | z.1∈Icc (0:ℝ) H} ∈ 𝓝[{z : ℝ × X | 0 ≤ z.1}] p := by
  have hh : {z : ℝ × X | z.1<H} ∈ 𝓝 p :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hp
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh] with z hz hzH
  exact ⟨hz,hzH.le⟩

lemma contDiffOn_halfspace_of_slabs {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × X → Y} {k : ℕ∞ω}
    (hf : ∀ T : ℝ, 0 ≤ T → ContDiffOn ℝ k f {z : ℝ × X | z.1∈Icc (0:ℝ) T}) :
    ContDiffOn ℝ k f {z : ℝ × X | 0 ≤ z.1} := by
  intro p hp
  change 0 ≤ p.1 at hp
  exact (hf (p.1+1) (by linarith) p ⟨hp,by linarith⟩).mono_of_mem_nhdsWithin
    (time_slab_mem_nhdsWithin (by linarith))

lemma timeContinuousL2_of_slabs {F : Field}
    (hF : ∀ H : ℝ, 0 ≤ H → ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec),
      ContinuousOn G (Icc (0:ℝ) H) ∧
      ∀ t∈Icc (0:ℝ) H, (G t : Vec → Vec) =ᵐ[volume] (fun x => F (t,x))) :
    TimeContinuousL2 F := by
  choose G hG he using fun H : ℝ => hF (max H 0) (le_max_right H 0)
  let g : ℝ → Lp Vec 2 (volume : Measure Vec) := fun t => G t t
  have hself (t : ℝ) (ht : 0 ≤ t) : (g t : Vec → Vec) =ᵐ[volume] (fun x => F (t,x)) :=
    he t t ⟨ht,le_max_left t 0⟩
  have heq (H t : ℝ) (ht : t∈Icc (0:ℝ) H) : g t=G H t := by
    apply Lp.ext
    exact (hself t ht.1).trans (he H t ⟨ht.1,ht.2.trans (le_max_left H 0)⟩).symm
  refine ⟨g,?_,hself⟩
  intro t ht
  have hmem : Icc (0:ℝ) (max (t+1) 0) ∈ 𝓝[Ici 0] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<t+1 by linarith))] with r hr hrH
    exact ⟨hr,hrH.le.trans (le_max_left (t+1) 0)⟩
  have hc := (hG (t+1) t ⟨ht,by linarith [le_max_left (t+1) 0]⟩).mono_of_mem_nhdsWithin hmem
  apply hc.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<t+1 by linarith))] with r hr hrH
  exact heq (t+1) r ⟨hr,hrH.le⟩

def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let L := fun (F : Field) (U : ℝ) => ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t ∈ Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)
  let A := fun (s : Solution ι) (U : ℝ) =>
    (∀ i, ContDiffOn ℝ ∞ (s.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ s.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ s.B (fieldSlab U) ∧
    (∀ i t, t ∈ Icc 0 U → ∀ z, 0 ≤ s.f i (t,z)) ∧ L s.E U ∧ L s.B U ∧
    (∃ C : Set Phase, IsCompact C ∧ ∀ i t, t ∈ Icc 0 U → tsupport (fun z => s.f i (t,z)) ⊆ C) ∧
    (∀ t, 0 ≤ t → t < U → (∀ α x p,
    derivWithin (fun t' => s.f α (t', x, p)) (Ici 0) t +
    (∑ i : Fin 3, velocity P α p i * partialDeriv (fun y => s.f α (t, y, p)) x i) +
    P.charge α * (∑ i : Fin 3, (s.E (t, x) + cross (velocity P α p) (s.B (t, x))) i *
      partialDeriv (fun p' => s.f α (t, x, p')) p i) = 0) ∧
  (∀ x, curl (fun y => s.B (t, y)) x =
    P.μ₀ • currentDensity P (fun α z => s.f α (t, z)) x +
      (P.μ₀ * P.ε₀) • derivWithin (fun t' => s.E (t', x)) (Ici 0) t) ∧
  (∀ x, curl (fun y => s.E (t, y)) x = -derivWithin (fun t' => s.B (t', x)) (Ici 0) t) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x =
    chargeDensity P (fun α z => s.f α (t, z)) x / P.ε₀) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)) ∧
    (∀ i z, s.f i (0,z) = d.f₀ i z) ∧ (∀ x, s.E (0,x) = d.E₀ x) ∧ ∀ x, s.B (0,x) = d.B₀ x
  ∀ H : ℝ, 0 ≤ H → ∃ U : ℝ, H < U ∧ ∃ s, A s U

def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let L := fun (F : Field) (U : ℝ) => ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t ∈ Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)
  let A := fun (s : Solution ι) (U : ℝ) =>
    (∀ i, ContDiffOn ℝ 1 (s.f i) (densitySlab U)) ∧ ContDiffOn ℝ 1 s.E (fieldSlab U) ∧ ContDiffOn ℝ 1 s.B (fieldSlab U) ∧
    (∀ i t, t ∈ Icc 0 U → ∀ z, 0 ≤ s.f i (t,z)) ∧ L s.E U ∧ L s.B U ∧
    (∃ C : Set Phase, IsCompact C ∧ ∀ i t, t ∈ Icc 0 U → tsupport (fun z => s.f i (t,z)) ⊆ C) ∧
    (∀ t, 0 ≤ t → t < U → (∀ α x p,
    derivWithin (fun t' => s.f α (t', x, p)) (Ici 0) t +
    (∑ i : Fin 3, velocity P α p i * partialDeriv (fun y => s.f α (t, y, p)) x i) +
    P.charge α * (∑ i : Fin 3, (s.E (t, x) + cross (velocity P α p) (s.B (t, x))) i *
      partialDeriv (fun p' => s.f α (t, x, p')) p i) = 0) ∧
  (∀ x, curl (fun y => s.B (t, y)) x =
    P.μ₀ • currentDensity P (fun α z => s.f α (t, z)) x +
      (P.μ₀ * P.ε₀) • derivWithin (fun t' => s.E (t', x)) (Ici 0) t) ∧
  (∀ x, curl (fun y => s.E (t, y)) x = -derivWithin (fun t' => s.B (t', x)) (Ici 0) t) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x =
    chargeDensity P (fun α z => s.f α (t, z)) x / P.ε₀) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)) ∧
    (∀ i z, s.f i (0,z) = d.f₀ i z) ∧ (∀ x, s.E (0,x) = d.E₀ x) ∧ ∀ x, s.B (0,x) = d.B₀ x
  ∀ s b U V t, A s U → A b V → 0 ≤ t → t < U → t < V → (∀ i z, s.f i (t,z) = b.f i (t,z)) ∧ (∀ x, s.E (t,x) = b.E (t,x)) ∧ ∀ x, s.B (t,x) = b.B (t,x)

theorem main : H1 → H2 → type_of% @OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations.main := by
  intro he hu ι _ P d hd
  have hpre := he ι P d hd
  choose U hU a hab using fun H : ℝ => hpre (max H 0) (le_max_right H 0)
  have un := hu ι P d hd
  have ha (t : ℝ) := hab t
  let s : Solution ι := ⟨fun i p => (a p.1).f i p,fun p => (a p.1).E p,fun p => (a p.1).B p⟩
  have heq (H t : ℝ) (ht : t∈Icc (0:ℝ) H) :
      (∀ i z, s.f i (t,z)=(a H).f i (t,z)) ∧
      (∀ x, s.E (t,x)=(a H).E (t,x)) ∧ (∀ x, s.B (t,x)=(a H).B (t,x)) := by
    apply un (a t) (a H) (U t) (U H) t _ _ ht.1 ((le_max_left t 0).trans_lt (hU t)) ((ht.2.trans (le_max_left H 0)).trans_lt (hU H)) <;>
      first | exact ⟨fun i => ((ha _).1 i).of_le (by simp), (ha _).2.1.of_le (by simp), (ha _).2.2.1.of_le (by simp), (ha _).2.2.2⟩
  have hsm : SmoothOnFiniteHorizons s := by
    intro T hT
    have htU : T ≤ U T := (le_max_left T 0).trans (hU T).le
    have sub {X : Type} : {z : ℝ × X | z.1 ∈ Icc 0 T} ⊆ {z | z.1 ∈ Icc 0 (U T)} := fun _ hp => ⟨hp.1,hp.2.trans htU⟩
    have hh := ha T
    exact ⟨fun i => ((hh.1 i).mono sub).congr (fun p hp => (heq T p.1 hp).1 i p.2),
      (hh.2.1.mono sub).congr (fun p hp => (heq T p.1 hp).2.1 p.2),
      (hh.2.2.1.mono sub).congr (fun p hp => (heq T p.1 hp).2.2 p.2)⟩
  have hregf (i : ι) : ContDiffOn ℝ 1 (s.f i) densityHalfSpace :=
    contDiffOn_halfspace_of_slabs (fun T ht => ((hsm T ht).1 i).of_le (by simp))
  have hregE : ContDiffOn ℝ 1 s.E fieldHalfSpace :=
    contDiffOn_halfspace_of_slabs (fun T ht => (hsm T ht).2.1.of_le (by simp))
  have hregB : ContDiffOn ℝ 1 s.B fieldHalfSpace :=
    contDiffOn_halfspace_of_slabs (fun T ht => (hsm T ht).2.2.of_le (by simp))
  have hpos (t : ℝ) (ht : 0 ≤ t) (i : ι) (z : Phase) : 0 ≤ s.f i (t,z) :=
    (ha t).2.2.2.1 i t ⟨ht,(le_max_left t 0).trans (hU t).le⟩ z
  have hL2E : TimeContinuousL2 s.E := by
    apply timeContinuousL2_of_slabs
    intro H hH
    obtain ⟨G,hG,hrep⟩ := (ha H).2.2.2.2.1
    refine ⟨G,hG.mono (Icc_subset_Icc_right ((le_max_left H 0).trans (hU H).le)),?_⟩
    intro t ht
    exact (hrep t ⟨ht.1,ht.2.trans ((le_max_left H 0).trans (hU H).le)⟩).trans
      (Filter.Eventually.of_forall fun x => ((heq H t ht).2.1 x).symm)
  have hL2B : TimeContinuousL2 s.B := by
    apply timeContinuousL2_of_slabs
    intro H hH
    obtain ⟨G,hG,hrep⟩ := (ha H).2.2.2.2.2.1
    refine ⟨G,hG.mono (Icc_subset_Icc_right ((le_max_left H 0).trans (hU H).le)),?_⟩
    intro t ht
    exact (hrep t ⟨ht.1,ht.2.trans ((le_max_left H 0).trans (hU H).le)⟩).trans
      (Filter.Eventually.of_forall fun x => ((heq H t ht).2.2 x).symm)
  have hcompact : CompactOnFiniteHorizons s := by
    intro H hH
    obtain ⟨K,hK,hk⟩ := (ha H).2.2.2.2.2.2.1
    refine ⟨K,hK,?_⟩
    intro i t ht
    rw [show (fun z => s.f i (t,z))=(fun z => (a H).f i (t,z)) from funext ((heq H t ht).1 i)]
    exact hk i t ⟨ht.1,ht.2.trans ((le_max_left H 0).trans (hU H).le)⟩
  have hequations : Equations P s := by
    intro t ht
    let H := t+1
    have htH : t ≤ H := by dsimp [H]; linarith
    have htU : t<U H := lt_of_le_of_lt (htH.trans (le_max_left H 0)) (hU H)
    have hh := (ha H).2.2.2.2.2.2.2.1 t ht htU
    have heqt := heq H t ⟨ht,htH⟩
    have hf (i : ι) (z : Phase) :
        derivWithin (fun r => s.f i (r,z)) (Ici 0) t =
          derivWithin (fun r => (a H).f i (r,z)) (Ici 0) t := by
      apply Filter.EventuallyEq.derivWithin_eq_of_mem (hx:=ht)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<H by dsimp [H]; linarith))] with r hr hrH
      exact (heq H r ⟨hr,hrH.le⟩).1 i z
    have hE (x : Vec) :
        derivWithin (fun r => s.E (r,x)) (Ici 0) t =
          derivWithin (fun r => (a H).E (r,x)) (Ici 0) t := by
      apply Filter.EventuallyEq.derivWithin_eq_of_mem (hx:=ht)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<H by dsimp [H]; linarith))] with r hr hrH
      exact (heq H r ⟨hr,hrH.le⟩).2.1 x
    have hB (x : Vec) :
        derivWithin (fun r => s.B (r,x)) (Ici 0) t =
          derivWithin (fun r => (a H).B (r,x)) (Ici 0) t := by
      apply Filter.EventuallyEq.derivWithin_eq_of_mem (hx:=ht)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t<H by dsimp [H]; linarith))] with r hr hrH
      exact (heq H r ⟨hr,hrH.le⟩).2.2 x
    simpa only [hf,hE,hB,heqt.1,heqt.2.1,heqt.2.2] using hh
  have hc : Classical P d s := ⟨hregf,hregE,hregB,(fun i t ht => hpos t ht i),hL2E,hL2B,hcompact,hequations,
    (ha 0).2.2.2.2.2.2.2.2.1,(ha 0).2.2.2.2.2.2.2.2.2.1,(ha 0).2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨s,hc,hsm,?_⟩
  intro b hb t ht
  let V := t + 1
  have hv : t < V := by dsimp [V]; linarith
  apply un s b V V t _ _ ht hv hv
  case _ =>
    obtain ⟨f,e,b',p,⟨L,hL,rL⟩,⟨M,hM,rM⟩,k,q,i,j,u⟩ := hc
    exact ⟨fun α => (f α).mono (fun _ h => h.1),e.mono (fun _ h => h.1),b'.mono (fun _ h => h.1),fun α r hr => p α r hr.1,
      ⟨L,hL.mono Icc_subset_Ici_self,fun r hr => rL r hr.1⟩,⟨M,hM.mono Icc_subset_Ici_self,fun r hr => rM r hr.1⟩,k V (ht.trans hv.le),fun r hr _ => q r hr,i,j,u⟩
  case _ =>
    obtain ⟨f,e,b',p,⟨L,hL,rL⟩,⟨M,hM,rM⟩,k,q,i,j,u⟩ := hb
    exact ⟨fun α => (f α).mono (fun _ h => h.1),e.mono (fun _ h => h.1),b'.mono (fun _ h => h.1),fun α r hr => p α r hr.1,
      ⟨L,hL.mono Icc_subset_Ici_self,fun r hr => rL r hr.1⟩,⟨M,hM.mono Icc_subset_Ici_self,fun r hr => rM r hr.1⟩,k V (ht.trans hv.le),fun r hr _ => q r hr,i,j,u⟩

end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1

end


/-! ## Reduction R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
theorem smooth_field {F : Field} {S U : Set ℝ} {n : WithTop ℕ∞} (a b : ℝ) (hmap : MapsTo (fun t => a*t) S U) (h : ContDiffOn ℝ n F {z | z.1 ∈ U}) : ContDiffOn ℝ n (fun z : ℝ × Vec => b • F (a*z.1,z.2)) {z | z.1 ∈ S} := by
  apply ContDiffOn.const_smul; apply h.comp (f := fun z : ℝ × Vec => (a*z.1,z.2)) _ (fun _ hz => hmap (show _ ∈ S from hz)); exact ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
theorem smooth_f {f : Density} {S U : Set ℝ} {n : WithTop ℕ∞} (a b r : ℝ) (hmap : MapsTo (fun t => a*t) S U) (h : ContDiffOn ℝ n f {z | z.1 ∈ U}) : ContDiffOn ℝ n (fun z : ℝ × Phase => b * f (a*z.1,z.2.1,r • z.2.2)) {z | z.1 ∈ S} := by
  apply contDiffOn_const.mul; apply h.comp (f := fun z : ℝ × Phase => (a*z.1,z.2.1,r • z.2.2)) _ (fun _ hz => hmap (show _ ∈ S from hz)); apply ContDiff.contDiffOn; fun_prop
theorem pullL {F : Field} {S U : Set ℝ} (a b : ℝ) (hm : MapsTo (fun t => a*t) S U)
    (h : ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G U ∧ ∀ t ∈ U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) :
    ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G S ∧ ∀ t ∈ S, (G t : Vec → Vec) =ᵐ[volume] fun x => b • F (a*t,x) := by
  obtain ⟨G,hG,he⟩ := h
  refine ⟨fun t => b • G (a*t),(hG.comp (continuous_const.mul continuous_id).continuousOn hm).const_smul b,?_⟩
  intro t ht; filter_upwards [Lp.coeFn_smul b (G (a*t)),he _ (hm ht)] with x hx hx'; rw [hx]; simp [hx']

def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  ∀ H : ℝ, 0 ≤ H → ∃ U : ℝ, H < U ∧ ∃ n : Solution ι,
  (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t, 0 ≤ t → t < U → (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Ici 0) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = (m i)^3 * d.f₀ i (z.1,m i • z.2)) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ ∀ x, n.B (0,x)=P.c • d.B₀ x

def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (s : Solution ι) (t : ℝ), 0 ≤ t →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  let n : Solution ι := ⟨fun i z => (m i)^3 * s.f i (P.c⁻¹*z.1,z.2.1,m i • z.2.2),fun z => s.E (P.c⁻¹*z.1,z.2),fun z => P.c • s.B (P.c⁻¹*z.1,z.2)⟩
  let u := P.c⁻¹*t
  (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Ici 0) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) → (∀ α x p,
    derivWithin (fun u' => s.f α (u', x, p)) (Ici 0) u +
    (∑ i : Fin 3, velocity P α p i * partialDeriv (fun y => s.f α (u, y, p)) x i) +
    P.charge α * (∑ i : Fin 3, (s.E (u, x) + cross (velocity P α p) (s.B (u, x))) i *
      partialDeriv (fun p' => s.f α (u, x, p')) p i) = 0)

def H3 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (s : Solution ι) (t : ℝ), 0 ≤ t →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  let n : Solution ι := ⟨fun i z => (m i)^3 * s.f i (P.c⁻¹*z.1,z.2.1,m i • z.2.2),fun z => s.E (P.c⁻¹*z.1,z.2),fun z => P.c • s.B (P.c⁻¹*z.1,z.2)⟩
  let u := P.c⁻¹*t
  ((∀ x, derivWithin (fun r => n.E (r,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) → (∀ x, curl (fun y => s.B (u, y)) x =
    P.μ₀ • currentDensity P (fun α z => s.f α (u, z)) x +
      (P.μ₀ * P.ε₀) • derivWithin (fun u' => s.E (u', x)) (Ici 0) u) ∧
  (∀ x, curl (fun y => s.E (u, y)) x = -derivWithin (fun u' => s.B (u', x)) (Ici 0) u) ∧
  (∀ x, divergence (fun y => s.E (u, y)) x =
    chargeDensity P (fun α z => s.f α (u, z)) x / P.ε₀) ∧
  (∀ x, divergence (fun y => s.B (u, y)) x = 0)

theorem main : H1 → H2 → H3 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1.H1 := by
  intro solv hv he ι _ P d hd L A H hH
  obtain ⟨U,hU,n,f,E,B,hpos,hL,⟨K,hK,hk⟩,eqn,f0,e0,b0⟩ := solv ι P d hd (P.c*H) (mul_nonneg P.c_pos.le hH)
  let m := fun i => P.mass i * P.c
  have hm (i) : 0 < m i := mul_pos (P.mass_pos i) P.c_pos
  let s : Solution ι := ⟨fun i z => ((m i)^3)⁻¹ * n.f i (P.c*z.1,z.2.1,(m i)⁻¹ • z.2.2),fun z => n.E (P.c*z.1,z.2),fun z => P.c⁻¹ • n.B (P.c*z.1,z.2)⟩
  have invn : (⟨fun i z => (m i)^3 * s.f i (P.c⁻¹*z.1,z.2.1,m i • z.2.2),fun z => s.E (P.c⁻¹*z.1,z.2),fun z => P.c • s.B (P.c⁻¹*z.1,z.2)⟩ : Solution ι) = n := by
    cases n; congr <;> funext <;> simp [s,← mul_assoc,smul_smul,P.c_pos.ne',(hm _).ne']
  have hmap : MapsTo (fun t => P.c*t) (Icc 0 (U/P.c)) (Icc 0 U) := fun t ht => ⟨mul_nonneg P.c_pos.le ht.1,by change P.c*t ≤ U; rw [mul_comm]; exact (le_div_iff₀ P.c_pos).mp ht.2⟩
  refine ⟨U/P.c,(lt_div_iff₀ P.c_pos).mpr (by simpa [mul_comm] using hU),s,?_⟩
  refine ⟨fun i => smooth_f _ _ _ hmap (f i),?_,smooth_field _ _ hmap B,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hh := smooth_field _ 1 hmap E; simp only [one_smul] at hh; exact hh
  · intro i t ht z; exact mul_nonneg (by have := hm i; positivity) (hpos i _ (hmap ht) _)
  · simpa only [one_smul] using pullL _ 1 hmap (hL n.E (by simp))
  · exact pullL _ _ hmap (hL n.B (by simp))
  · let e (i : ι) : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 (m i)⁻¹ (inv_ne_zero (hm i).ne')))
    refine ⟨⋃ i, (e i) ⁻¹' K,isCompact_iUnion (fun i => (e i).isCompact_preimage.mpr hK),?_⟩
    intro i t ht; apply Subset.trans _ (subset_iUnion (fun j => (e j) ⁻¹' K) i)
    apply closure_minimal _ (hK.isClosed.preimage (e i).continuous)
    intro z hz; apply hk i _ (hmap ht); apply subset_closure
    intro hh; apply hz; change ((m i)^3)⁻¹ * n.f i (P.c*t,(e i) z) = 0; change n.f i (P.c*t,(e i) z) = 0 at hh; rw [hh,mul_zero]
  · intro t ht htU
    have hn := eqn (P.c*t) (mul_nonneg P.c_pos.le ht) (by rw [mul_comm]; exact (lt_div_iff₀ P.c_pos).mp htU)
    rw [← invn] at hn
    have h₁ := hv ι P s _ (mul_nonneg P.c_pos.le ht) hn.1
    have h₂ := he ι P s _ (mul_nonneg P.c_pos.le ht) hn.2
    simpa only [← mul_assoc, inv_mul_cancel₀ P.c_pos.ne',one_mul] using And.intro h₁ h₂
  · intro i z; change ((m i)^3)⁻¹ * n.f i (P.c*0,z.1,(m i)⁻¹ • z.2) = _; rw [mul_zero,f0]; change ((m i)^3)⁻¹ * ((m i)^3 * d.f₀ i (z.1,m i • ((m i)⁻¹ • z.2))) = _; simp [smul_smul,(hm i).ne']
  · intro x; simp [s,e0]
  · intro x; simp [s,b0,smul_smul,P.c_pos.ne']
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1

end


/-! ## Reduction R1.H2.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let L := fun (F : Field) (U : ℝ) => ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t ∈ Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)
  let A := fun (s : Solution ι) (U : ℝ) =>
    (∀ i, ContDiffOn ℝ 1 (s.f i) (densitySlab U)) ∧ ContDiffOn ℝ 1 s.E (fieldSlab U) ∧ ContDiffOn ℝ 1 s.B (fieldSlab U) ∧
    (∀ i t, t ∈ Icc 0 U → ∀ z, 0 ≤ s.f i (t,z)) ∧ L s.E U ∧ L s.B U ∧
    (∃ C : Set Phase, IsCompact C ∧ ∀ i t, t ∈ Icc 0 U → tsupport (fun z => s.f i (t,z)) ⊆ C) ∧
    (∀ t, 0 ≤ t → t < U → (∀ α x p,
    derivWithin (fun t' => s.f α (t', x, p)) (Ici 0) t +
    (∑ i : Fin 3, velocity P α p i * partialDeriv (fun y => s.f α (t, y, p)) x i) +
    P.charge α * (∑ i : Fin 3, (s.E (t, x) + cross (velocity P α p) (s.B (t, x))) i *
      partialDeriv (fun p' => s.f α (t, x, p')) p i) = 0) ∧
  (∀ x, curl (fun y => s.B (t, y)) x =
    P.μ₀ • currentDensity P (fun α z => s.f α (t, z)) x +
      (P.μ₀ * P.ε₀) • derivWithin (fun t' => s.E (t', x)) (Ici 0) t) ∧
  (∀ x, curl (fun y => s.E (t, y)) x = -derivWithin (fun t' => s.B (t', x)) (Ici 0) t) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x =
    chargeDensity P (fun α z => s.f α (t, z)) x / P.ε₀) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)) ∧
    (∀ i z, s.f i (0,z) = d.f₀ i z) ∧ (∀ x, s.E (0,x) = d.E₀ x) ∧ ∀ x, s.B (0,x) = d.B₀ x
  ∀ s b U V t, A s U → A b V → 0 ≤ t → t < U → t < V → ∀ x, (∀ i, Integrable (fun v : Vec => (s.f i (t,x,v) - b.f i (t,x,v))^2)) ∧ ‖s.E (t,x)-b.E (t,x)‖^2 + ‖s.B (t,x)-b.B (t,x)‖^2 + ∑ i, ∫ v : Vec, (s.f i (t,x,v)-b.f i (t,x,v))^2 = 0

def H2 : Prop := ∀ (ι : Type) [Fintype ι] (e b : Vec) (g : ι → Vec → ℝ), (∀ i, Continuous (g i)) →
    (∀ i, Integrable (fun v => g i v ^ 2)) →
    ‖e‖^2 + ‖b‖^2 + (∑ i, ∫ v, g i v ^ 2) = 0 → e = 0 ∧ b = 0 ∧ ∀ i v, g i v = 0

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1.H2 := by
  intro henergy hzero ι _ P d hd L A s b U V t hs hb ht hU hV
  have h (x : Vec) := henergy ι P d hd s b U V t hs hb ht hU hV x
  have hc (v : Solution ι) (i : ι) (x : Vec) (W : ℝ) (htW : t < W)
      (hv : ContDiffOn ℝ 1 (v.f i) (densitySlab W)) : Continuous (fun p : Vec => v.f i (t,x,p)) := by
    apply hv.continuousOn.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact fun _ => ⟨ht,htW.le⟩
  have eq (x : Vec) := hzero ι _ _ (fun i v => s.f i (t,x,v) - b.f i (t,x,v))
    (fun i => (hc s i x U hU (hs.1 i)).sub (hc b i x V hV (hb.1 i))) (h x).1 (h x).2
  exact ⟨fun i z => sub_eq_zero.mp ((eq z.1).2.2 i z.2),fun x => sub_eq_zero.mp (eq x).1,fun x => sub_eq_zero.mp (eq x).2.1⟩
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1

end


/-! ## Reduction R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  let A := fun (U : ℝ) (n : Solution ι) => ((∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t, 0 ≤ t → t < U → (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Ici 0) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = (m i)^3 * d.f₀ i (z.1,m i • z.2)) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ ∀ x, n.B (0,x)=P.c • d.B₀ x) ∧ ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖n.E (t,x)‖+‖n.B (t,x)‖ ≤ C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∃ S : ℝ → Solution ι → Prop, (∀ U s, S U s → A U s) ∧ (∃ U>0, ∃ s, S U s) ∧ ∀ H R : ℝ, 0≤H → ∃ δ>0, ∀ U, 0<U → U≤H → ∀ s, S U s → cap R U s → ∃ a, S (U+δ) a

def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  let A := fun (U : ℝ) (n : Solution ι) => ((∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t, 0 ≤ t → t < U → (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Ici 0) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = (m i)^3 * d.f₀ i (z.1,m i • z.2)) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ ∀ x, n.B (0,x)=P.c • d.B₀ x) ∧ ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖n.E (t,x)‖+‖n.B (t,x)‖ ≤ C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ H : ℝ, 0≤H → ∃ R, ∀ U, 0<U → U≤H → ∀ s, A U s → cap R U s

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H1 := by
  intro loc occ ι _ P d hd v m H hH
  obtain ⟨S,hS,⟨U₀,h₀,s₀,hs₀⟩,hr⟩ := loc ι P d hd
  obtain ⟨R,hR⟩ := occ ι P d hd H hH
  obtain ⟨δ,hδ,step⟩ := hr H R hH
  by_contra hno
  have leH U s (h : S U s) : U ≤ H := le_of_not_gt fun hu => hno ⟨U,hu,s,(hS U s h).1⟩
  have it (n : ℕ) : ∃ s, S (U₀+n*δ) s := by
    induction n with
    | zero => simpa using (show ∃ a, S U₀ a from ⟨s₀,hs₀⟩)
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      have hp : 0 < U₀+n*δ := by positivity
      have hl := leH _ _ hs
      simpa only [Nat.cast_succ,add_mul,one_mul,←add_assoc] using step _ hp hl _ hs (hR _ hp hl _ (hS _ _ hs))
  obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
  obtain ⟨s,hs⟩ := it n
  linarith [leH _ _ hs,(div_lt_iff₀ hδ).mp hn]
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  ∀ J : ℝ, 0≤J → ∃ δ>0, ∀ d, Admissible P d → ctl J d → ∃ s, A d δ s

def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  let D := fun (s : Solution ι) (U : ℝ) => (⟨fun i z => s.f i (U,z),fun x => s.E (U,x),fun x => s.B (U,x)⟩ : Datum ι)
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ J≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → Admissible P (D s U) ∧ ctl J (D s U)

def H3 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let D := fun (s : Solution ι) (U : ℝ) => (⟨fun i z => s.f i (U,z),fun x => s.E (U,x),fun x => s.B (U,x)⟩ : Datum ι)
  ∀ d U V, 0<U → 0<V → ∀ s a, A d U s → A (D s U) V a → ∃ b, A d (U+V) b

def H4 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  ∀ d, Admissible P d →
  let m := fun i => P.mass i * P.c
  let g : Datum ι := ⟨fun i z => (m i)^3 * d.f₀ i (z.1,m i • z.2),d.E₀,fun x => P.c • d.B₀ x⟩
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  Admissible P g ∧ ∃ J≥0, ctl J g

private lemma beforeDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → W) {t T : ℝ} (ht : t<T) : derivWithin f (Ici 0) t=derivWithin f (Icc 0 T) t := by
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds ht] with r hr
  change (0≤r) = (0≤r ∧ r≤T)
  exact propext ⟨fun h => ⟨h,hr.le⟩,fun h => h.1⟩
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1.H1 := by
  intro loc est paste init ι _ P d hd v m A cap
  let g : Datum ι := ⟨fun i z => (m i)^3 * d.f₀ i (z.1,m i • z.2),d.E₀,fun x => P.c • d.B₀ x⟩
  obtain ⟨hg,J,hJ,hctl⟩ := init ι P d hd
  obtain ⟨V,hV,localAt⟩ := loc ι P J hJ
  obtain ⟨s₀,hs₀⟩ := localAt g hg hctl
  let S := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  refine ⟨S g,?_,⟨V,hV,s₀,hs₀⟩,?_⟩
  · intro U s hs
    obtain ⟨hf,he,hb,hn,hl,hc,eq,fi,ei,bi,jets⟩ := hs
    refine ⟨⟨hf,he,hb,hn,hl,hc,?_,fi,ei,bi⟩,?_⟩
    · intro t ht hU; simpa only [beforeDeriv _ hU] using eq t ⟨ht,hU.le⟩
    · obtain ⟨E,hE⟩ := jets s.E (by simp) 0
      obtain ⟨B,hB⟩ := jets s.B (by simp) 0
      refine ⟨E+B,fun t ht x => ?_⟩
      simpa only [norm_iteratedFDeriv_zero] using add_le_add (hE t ht x) (hB t ht x)
  · intro H R hH
    obtain ⟨L,hL,ends⟩ := est ι P g hg H R hH
    obtain ⟨δ,hδ,solve⟩ := loc ι P L hL
    refine ⟨δ,hδ,?_⟩
    intro U hu huH s hs hR
    obtain ⟨had,hc⟩ := ends U hu huH s hs hR
    obtain ⟨a,ha⟩ := solve _ had hc
    exact paste ι P g U δ hu hδ s a hs ha
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H2.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m := fun i => P.mass i * P.c
  let A := fun (U : ℝ) (n : Solution ι) => ((∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t, 0 ≤ t → t < U → (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Ici 0) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = (m i)^3 * d.f₀ i (z.1,m i • z.2)) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ ∀ x, n.B (0,x)=P.c • d.B₀ x) ∧ ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖n.E (t,x)‖+‖n.B (t,x)‖ ≤ C
  let gap := fun (t : ℕ → ℝ) (j : ℕ) => t (j+1)-t j
  let cost := fun (M A : ℝ) (k : ℕ) (t : ℕ → ℝ) => ∀ j<k, 0≤gap t j ∧ (1:ℝ)/2 ≤ 1024*M*Real.sqrt (gap t j)+1024^2*A*gap t j*((j:ℝ)+1)
  ∀ H : ℝ, 0≤H → ∃ M>0, ∃ A₀>0, ∃ N : ℕ, ∀ k : ℕ, ∀ U, 0<U → U≤H → ∀ s, A U s → (∃ i, ∃ t∈Icc 0 U, ∃ x p, (2:ℝ)^(N+k)<‖p‖ ∧ s.f i (t,x,p)≠0) → ∃ t : ℕ → ℝ, 0≤t 0 ∧ t k≤U ∧ cost M A₀ k t

def H2 : Prop := let gap := fun (t : ℕ → ℝ) (j : ℕ) => t (j+1)-t j
  let cost := fun (M A : ℝ) (k : ℕ) (t : ℕ → ℝ) => ∀ j<k, 0≤gap t j ∧ (1:ℝ)/2 ≤ 1024*M*Real.sqrt (gap t j)+1024^2*A*gap t j*((j:ℝ)+1)
  ∀ M A H : ℝ, 0<M → 0<A → ∃ k : ℕ, ∀ t : ℕ → ℝ, 0≤t 0 → t k≤H → ¬cost M A k t

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1.H2 := by
  intro passage bound ι _ P d hd v m A cap H hH
  obtain ⟨M,hM,L,hL,N,h⟩ := passage ι P d hd H hH
  obtain ⟨k,hk⟩ := bound M L H hM hL
  refine ⟨(2:ℝ)^(N+k),?_⟩
  intro U hu huH s hs i t ht x p hp
  by_contra hn
  obtain ⟨τ,h₀,hτ,hcost⟩ := h k U hu huH s hs ⟨i,t,ht,x,p,hp,hn⟩
  exact hk τ h₀ (hτ.trans huH) hcost
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  ∀ J : ℝ,0≤J → ∃ T>0,let I:=Icc 0 T; ∀ d,Admissible P d → ctl J d → ∃ s : Solution ι,((∀ i,ContDiffOn ℝ 1 (s.f i) (densitySlab T)) ∧ (∀ F∈({s.E,s.B} : Set Field),ContDiffOn ℝ 1 F (fieldSlab T)) ∧ (∃ K : Set Phase,IsCompact K ∧ ∀ i,∀ t∈I,tsupport (fun z=>s.f i (t,z))⊆K) ∧ (∀ t∈I,(∀ i x p, derivWithin (fun r=>s.f i (r,x,p)) I t+(∑ j,v p j*partialDeriv (fun y=>s.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (s.E (t,x)+cross (v p) (s.B (t,x)))) j*partialDeriv (fun w=>s.f i (t,x,w)) p j)=0) ∧ (∀ x,derivWithin (fun r=>s.E (r,x)) I t-curl (fun y=>s.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀) • ∫ p : Vec,s.f i (t,x,p) • v p)) ∧ (∀ x,derivWithin (fun r=>s.B (r,x)) I t+curl (fun y=>s.E (t,y)) x=0) ∧ (∀ x,divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ p : Vec,s.f i (t,x,p))) ∧ ∀ x,divergence (fun y=>s.B (t,y)) x=0) ∧ (∀ i,(∀ t∈I,ContDiff ℝ ∞ (fun x=>s.f i (t,x))) ∧ ∀ k : ℕ,ContinuousOn (fun q : ℝ×Phase=>iteratedFDeriv ℝ k (fun x=>s.f i (q.1,x)) q.2) {q|q.1∈I}) ∧ ∀ F∈({s.E,s.B} : Set Field),(∀ t∈I,ContDiff ℝ ∞ (fun x=>F (t,x))) ∧ ∀ k : ℕ,ContinuousOn (fun q : ℝ×Vec=>iteratedFDeriv ℝ k (fun x=>F (q.1,x)) q.2) {q|q.1∈I}) ∧ (∀ i,∀ t∈I,∀ z,0 ≤ s.f i (t,z)) ∧ (∀ F∈({s.E,s.B} : Set Field),∃ G : ℝ→Lp Vec 2 volume,ContinuousOn G I ∧ ∀ t∈I,(G t : Vec→Vec)=ᵐ[volume] fun x=>F (t,x)) ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧ ∀ F∈({s.E,s.B} : Set Field),∀ k : ℕ,∃ C : ℝ,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>F (t,y)) x‖≤C
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ T : ℝ,0<T → ∀ s : Solution ι,let I:=Icc 0 T; ((∀ i,ContDiffOn ℝ 1 (s.f i) (densitySlab T)) ∧ (∀ F∈({s.E,s.B} : Set Field),ContDiffOn ℝ 1 F (fieldSlab T)) ∧ (∃ K : Set Phase,IsCompact K ∧ ∀ i,∀ t∈I,tsupport (fun z=>s.f i (t,z))⊆K) ∧ (∀ t∈I,(∀ i x p, derivWithin (fun r=>s.f i (r,x,p)) I t+(∑ j,v p j*partialDeriv (fun y=>s.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (s.E (t,x)+cross (v p) (s.B (t,x)))) j*partialDeriv (fun w=>s.f i (t,x,w)) p j)=0) ∧ (∀ x,derivWithin (fun r=>s.E (r,x)) I t-curl (fun y=>s.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀) • ∫ p : Vec,s.f i (t,x,p) • v p)) ∧ (∀ x,derivWithin (fun r=>s.B (r,x)) I t+curl (fun y=>s.E (t,y)) x=0) ∧ (∀ x,divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ p : Vec,s.f i (t,x,p))) ∧ ∀ x,divergence (fun y=>s.B (t,y)) x=0) ∧ (∀ i,(∀ t∈I,ContDiff ℝ ∞ (fun x=>s.f i (t,x))) ∧ ∀ k : ℕ,ContinuousOn (fun q : ℝ×Phase=>iteratedFDeriv ℝ k (fun x=>s.f i (q.1,x)) q.2) {q|q.1∈I}) ∧ ∀ F∈({s.E,s.B} : Set Field),(∀ t∈I,ContDiff ℝ ∞ (fun x=>F (t,x))) ∧ ∀ k : ℕ,ContinuousOn (fun q : ℝ×Vec=>iteratedFDeriv ℝ k (fun x=>F (q.1,x)) q.2) {q|q.1∈I}) → (∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T)) ∧ ContDiffOn ℝ ∞ s.E (fieldSlab T) ∧ ContDiffOn ℝ ∞ s.B (fieldSlab T)
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro seq smooth ι _ P v A ctl J hJ
  obtain ⟨T,hT,all⟩ := seq ι P J hJ
  refine ⟨T,hT,?_⟩
  intro d hd hc
  obtain ⟨s,cert,hn,hL,hf,he,hb,hj⟩ := all d hd hc
  obtain ⟨fs,es,bs⟩ := smooth ι P T hT s cert
  exact ⟨s,fs,es,bs,hn,hL,cert.2.2.1,cert.2.2.2.1,hf,he,hb,hj⟩
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1.H2.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤1, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  let D := fun (s : Solution ι) (U : ℝ) => (⟨fun i z => s.f i (U,z),fun x => s.E (U,x),fun x => s.B (U,x)⟩ : Datum ι)
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ J≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → ctl J (D s U)
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ D≥0, ∃ K≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → ∃ u : ℝ → Phase → ℝ,
    (∀ t∈Icc 0 U, ∀ x : Vec, ∀ F∈({s.E,s.B} : Set Field), ‖iteratedFDeriv ℝ 2 (fun y => F (t,y)) x‖ ≤ u t (x,0)) ∧
    (∃ C≥0, ∀ t∈Icc 0 U, ∀ z, u t z≤C) ∧
    ∀ g : ℝ → ℝ, Continuous g → (∀ t∈Icc 0 U, ∀ z, u t z≤g t) → ∀ t∈Icc 0 U, ∀ z, u t z≤D+K*(∫ r in Icc (0:ℝ) t, 1+g r)
def H3 : Prop := ∀ (D C H : ℝ), 0≤D → 0≤C →
    ∃ Z : ℝ, 0≤Z ∧ ∀ (U : ℝ), U≤H → ∀ (u : ℝ → Phase → ℝ),
      (∃ L : ℝ, 0≤L ∧ ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤L) →
      (∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r)) →
      ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤Z
theorem main : H1 → H2 → H3 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro low jet vol ι _ P v A ctl D cap d hd H R hH
  obtain ⟨L,hL,hl⟩ := low ι P d hd H R hH
  obtain ⟨C,hC,K,hK,he⟩ := jet ι P d hd H R hH
  obtain ⟨Z,hZ,hz⟩ := vol C K H hC hK
  refine ⟨max L Z, hL.trans (le_max_left _ _), ?_⟩
  intro U hU hUH s hs hp
  have ht : U∈Icc (0:ℝ) U := ⟨hU.le,le_rfl⟩
  obtain ⟨a,b,c,e⟩ := hl U hU hUH s hs hp
  obtain ⟨u,hf2,hb,hv⟩ := he U hU hUH s hs hp
  have hh := hz U hUH u hb hv U ht
  obtain ⟨hf,hE,hB,hn,hlp,⟨S,hS,hsup⟩,eq,_,_,_,jets⟩ := hs
  have hF (F : Field) (hF : F∈({s.E,s.B} : Set Field)) (hsm : ContDiffOn ℝ ∞ F (fieldSlab U)) : BoundedSmooth (fun x => F (U,x)) := by
    refine ⟨hsm.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht),fun k => ?_⟩
    obtain ⟨J,hJ⟩ := jets F hF k
    exact ⟨J,hJ U ht⟩
  have hLp (F : Field) (hF : F∈({s.E,s.B} : Set Field)) : MemLp (fun x => F (U,x)) 2 volume := by
    obtain ⟨G,_,hg⟩ := hlp F hF
    exact (Lp.memLp (G U)).ae_eq (hg U ht)
  constructor
  · refine ⟨fun i => ⟨(hf i).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ht),hS.of_isClosed_subset (isClosed_tsupport _) (hsup i U ht),hn i U ht⟩,hF _ (by simp) hE,hF _ (by simp) hB,hLp _ (by simp),hLp _ (by simp),?_,(eq U ht).2.2.2.2⟩
    intro x
    rw [(eq U ht).2.2.2.1 x, chargeDensity, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; dsimp [D]; ring
  · refine ⟨fun i z => (a i z).trans (le_max_left _ _),fun i z h => (b i z h).trans (le_max_left _ _),fun i z w => (c i z w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
    intro F hF k hk x
    by_cases h : k≤1
    · exact (e F hF k h x).trans (le_max_left _ _)
    · have : k=2 := by omega
      subst k
      rcases mem_insert_iff.mp hF with rfl | hF
      · exact (hf2 U ht x s.E (by simp)).trans ((hh _).trans (le_max_right _ _))
      · rw [mem_singleton_iff] at hF; subst F
        exact (hf2 U ht x s.B (by simp)).trans ((hh _).trans (le_max_right _ _))
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H2.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι) (d:Datum ι),Admissible P d→
  let v:=fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m:=fun i=>P.mass i*P.c
  let A:=fun (U:ℝ) (n:Solution ι)=>
   let E:=n.E; let B:=n.B; let f:=n.f
   ((∀ i,ContDiffOn ℝ ∞ (f i) (densitySlab U))∧ContDiffOn ℝ ∞ E (fieldSlab U)∧ContDiffOn ℝ ∞ B (fieldSlab U)∧
  (∀ i,∀ t∈Icc 0 U,∀ z,0≤f i (t,z))∧
  (∀ F∈({E,B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (Icc 0 U)∧∀ t∈Icc 0 U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈Icc 0 U,tsupport (fun z=>f i (t,z)) ⊆ K)∧
  (∀ t,0≤t→t<U→(∀ i x p,derivWithin (fun r=>f i (r,x,p)) (Ici 0) t+(∑ j,v p j*partialDeriv (fun y=>f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (E (t,x)+cross (v p) (B (t,x)))) j*partialDeriv (fun w=>f i (t,x,w)) p j)=0)∧(∀ x,derivWithin (fun r=>E (r,x)) (Ici 0) t - curl (fun y=>B (t,y)) x=-(∑ i,(P.charge i/P.ε₀) • ∫ p:Vec,f i (t,x,p) • v p))∧(∀ x,derivWithin (fun r=>B (r,x)) (Ici 0) t+curl (fun y=>E (t,y)) x=0)∧(∀ x,divergence (fun y=>E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,f i (t,x,p))∧∀ x,divergence (fun y=>B (t,y)) x=0)∧
  (∀ i z,f i (0,z)=(m i)^3*d.f₀ i (z.1,m i • z.2))∧(∀ x,E (0,x)=d.E₀ x)∧∀ x,B (0,x)=P.c • d.B₀ x)∧∃ C:ℝ,∀ t∈Icc 0 U,∀ x,‖E (t,x)‖+‖B (t,x)‖≤C
  let q:=fun p : Vec => Real.sqrt (1+‖p‖^2)
  ∀ H:ℝ,0≤H→∃ M>0,∃ A₁>0,∃ P₀ Q₀:ℝ,∀ T,0<T→T≤H→∀ s,A T s→∀ R,
    (∃ i,∃ t∈Icc 0 T,∃ x p,R<‖p‖∧s.f i (t,x,p)≠0)→
    ∃ (V:(ι×Phase)→ℝ→Vec) (K:Set (ι×Phase)) (Q:ℝ→ℝ),Q 0≤Q₀∧ContinuousOn Q (Ico 0 T)∧
    (∀ z∈K,ContinuousOn (V z) (Ico 0 T))∧
    (∀ t∈Ico 0 T,∀ z∈K,q (V z t)≤Q t)∧
    (∀ t∈Ico 0 T,∃ z∈K,Q t=q (V z t))∧
    (∀ τ∈Ico 0 T,∀ k:ℕ,P₀≤(2:ℝ)^k→
    (∀ t∈Icc 0 τ,∀ z∈K,1024*q (V z t)≤(2:ℝ)^k)→
    ∀ z∈K,∀ (n:ℕ) (a b:ℝ),0≤a→a≤b→b≤τ→(∀ t∈Icc a b,(2:ℝ)^n/8≤q (V z t)∧q (V z t)≤8*(2:ℝ)^n)→‖V z b-V z a‖≤M*(2^k)*Real.sqrt (b-a)+A₁*(b-a)*(((2:ℝ)^k)^2*Real.log (2+2^k)/(2:ℝ)^n))∧∃ u∈Ico 0 T,R≤Q u

def H2 : Prop := let q := fun p : Vec => Real.sqrt (1+‖p‖^2)
  ∀ (α : Type) (M A P₀ Q₀ : ℝ), 0<M → 0<A → ∃ A₀>0, ∃ N : ℕ, ∀ (k : ℕ) (T : ℝ) (V : α → ℝ → Vec) (K : Set α) (Q : ℝ → ℝ),
    (Q 0 ≤ Q₀ ∧ ContinuousOn Q (Ico 0 T) ∧
    (∀ z∈K, ContinuousOn (V z) (Ico 0 T)) ∧
    (∀ t∈Ico 0 T, ∀ z∈K, q (V z t)≤Q t) ∧
    (∀ t∈Ico 0 T, ∃ z∈K, Q t=q (V z t)) ∧
    (∀ τ ∈ Ico 0 T, ∀ k : ℕ, P₀ ≤ (2 : ℝ)^k →
    (∀ t ∈ Icc 0 τ, ∀ z ∈ K, 1024*q (V z t) ≤ (2 : ℝ)^k) →
    ∀ z ∈ K, ∀ (n : ℕ) (a b : ℝ), 0≤a → a≤b → b≤τ → (∀ t∈Icc a b, (2:ℝ)^n/8≤q (V z t) ∧ q (V z t)≤8*(2:ℝ)^n) → ‖V z b-V z a‖≤M*(2^k)*Real.sqrt (b-a)+A*(b-a)*(((2:ℝ)^k)^2*Real.log (2+2^k)/(2:ℝ)^n)) ∧ ∃ u∈Ico 0 T, (2:ℝ)^(N+k)≤Q u) →
    ∃ t : ℕ → ℝ, 0≤t 0 ∧ t k≤T ∧ ∀ j<k, 0≤t (j+1)-t j ∧
      (1:ℝ)/2≤1024*M*Real.sqrt (t (j+1)-t j)+1024^2*A₀*(t (j+1)-t j)*((j:ℝ)+1)

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hp hf ι _ P d hd v m A gap cost H hH
  obtain ⟨M,hM,B,hB,P₀,Q₀,hp⟩ := hp ι P d hd H hH
  obtain ⟨L,hL,N,hf⟩ := hf (ι × Phase) M B P₀ Q₀ hM hB
  refine ⟨M,hM,L,hL,N,?_⟩
  intro k U hU hUH s hs hh
  obtain ⟨V,K,Q,h⟩ := hp U hU hUH s hs _ hh
  exact hf k U V K Q h
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  ∀ J : ℝ,0≤J → ∃ T>0,let I:=Icc 0 T; ∀ d,Admissible P d → ctl J d → let A := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) (h : ℝ×V→W) => (∀ n,ContDiff ℝ ∞ (g n)) ∧ TendstoUniformlyOn g h atTop {p|p.1∈I} ∧ ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; ∃ (u : ℕ→Solution ι) (s : Solution ι),(∀ i,A (fun n=>(u n).f i) (s.f i)) ∧ A (fun n=>(u n).E) s.E ∧ A (fun n=>(u n).B) s.B ∧ (∃ K : Set Phase,IsCompact K ∧ ∀ n i,∀ t∈I,tsupport (fun z=>(u n).f i (t,z))⊆K) ∧ (∃ K : Set Phase,IsCompact K ∧ ∀ i,∀ t∈I,tsupport (fun z=>s.f i (t,z))⊆K) ∧ (∀ n,∀ t∈I,∀ x,let r:=u n; fderiv ℝ r.E (t,x) (1,0)=curl (fun y=>r.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,r.f i (t,x,w) • v w) ∧ fderiv ℝ r.B (t,x) (1,0)= -curl (fun y=>r.E (t,y)) x ∧ divergence (fun y=>r.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,r.f i (t,x,w)) ∧ divergence (fun y=>r.B (t,y)) x=0) ∧ (∀ n i,∀ t∈I,∀ z : Phase,let r:=u n; fderiv ℝ ((u (n+1)).f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (r.E (t,z.1)+cross (v z.2) (r.B (t,z.1))))=0) ∧ (∀ i,∀ t∈I,∀ z,0 ≤ s.f i (t,z)) ∧ (∀ F∈({s.E,s.B} : Set Field),∃ G : ℝ→Lp Vec 2 volume,ContinuousOn G I ∧ ∀ t∈I,(G t : Vec→Vec)=ᵐ[volume] fun x=>F (t,x)) ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x)
def H2 : Prop := ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W], ∀ T : ℝ,0<T → let I:=Icc 0 T; let A := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) (h : ℝ×V→W) => (∀ n,ContDiff ℝ ∞ (g n)) ∧ TendstoUniformlyOn g h atTop {p|p.1∈I} ∧ ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; ∀ (g : ℕ→ℝ×V→W) (h : ℝ×V→W),A g h → (∀ t∈I,ContDiff ℝ ∞ (fun x=>h (t,x))) ∧ (∀ k : ℕ,ContinuousOn (fun p : ℝ×V=>iteratedFDeriv ℝ k (fun y=>h (p.1,y)) p.2) {p|p.1∈I}) ∧ ∀ k : ℕ,∃ C : ℝ,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>h (t,y)) x‖≤C
def H3 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ T : ℝ,0<T → let I:=Icc 0 T; let A := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) (h : ℝ×V→W) => (∀ n,ContDiff ℝ ∞ (g n)) ∧ TendstoUniformlyOn g h atTop {p|p.1∈I} ∧ ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; ∀ (u : ℕ→Solution ι) (s : Solution ι),(∀ i,A (fun n=>(u n).f i) (s.f i)) → A (fun n=>(u n).E) s.E → A (fun n=>(u n).B) s.B → (∃ K : Set Phase,IsCompact K ∧ ∀ n i,∀ t∈I,tsupport (fun z=>(u n).f i (t,z))⊆K) → (∀ n,∀ t∈I,∀ x,let r:=u n; fderiv ℝ r.E (t,x) (1,0)=curl (fun y=>r.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,r.f i (t,x,w) • v w) ∧ fderiv ℝ r.B (t,x) (1,0)= -curl (fun y=>r.E (t,y)) x ∧ divergence (fun y=>r.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,r.f i (t,x,w)) ∧ divergence (fun y=>r.B (t,y)) x=0) → ContDiffOn ℝ 1 s.E (fieldSlab T) ∧ ContDiffOn ℝ 1 s.B (fieldSlab T) ∧ ∀ t∈I,(∀ x,derivWithin (fun r=>s.E (r,x)) I t-curl (fun y=>s.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀) • ∫ p : Vec,s.f i (t,x,p) • v p)) ∧ (∀ x,derivWithin (fun r=>s.B (r,x)) I t+curl (fun y=>s.E (t,y)) x=0) ∧ (∀ x,divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ p : Vec,s.f i (t,x,p))) ∧ ∀ x,divergence (fun y=>s.B (t,y)) x=0
def H4 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ T : ℝ,0<T → let I:=Icc 0 T; let A := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) (h : ℝ×V→W) => (∀ n,ContDiff ℝ ∞ (g n)) ∧ TendstoUniformlyOn g h atTop {p|p.1∈I} ∧ ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; ∀ (u : ℕ→Solution ι) (s : Solution ι),(∀ i,A (fun n=>(u n).f i) (s.f i)) → A (fun n=>(u n).E) s.E → A (fun n=>(u n).B) s.B → (∀ n i,∀ t∈I,∀ z : Phase,let r:=u n; fderiv ℝ ((u (n+1)).f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (r.E (t,z.1)+cross (v z.2) (r.B (t,z.1))))=0) → (∀ i,ContDiffOn ℝ 1 (s.f i) (densitySlab T)) ∧ ∀ t∈I,(∀ i x p, derivWithin (fun r=>s.f i (r,x,p)) I t+(∑ j,v p j*partialDeriv (fun y=>s.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (s.E (t,x)+cross (v p) (s.B (t,x)))) j*partialDeriv (fun w=>s.f i (t,x,w)) p j)=0)
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro seq spatial maxwell transport ι _ P v ctl J hJ
  obtain ⟨T,hT,all⟩ := seq ι P J hJ
  refine ⟨T,hT,?_⟩
  intro I d hd hc
  obtain ⟨u,s,f,e,b,K,K',m,tr,hn,l2,init⟩ := all d hd hc
  obtain ⟨ce,cb,me⟩ := maxwell ι P T hT u s f e b K m
  obtain ⟨cf,te⟩ := transport ι P T hT u s f e b tr
  have ef := spatial Vec Vec T hT _ _ e
  have bf := spatial Vec Vec T hT _ _ b
  have pf i := spatial Phase ℝ T hT _ _ (f i)
  refine ⟨s,⟨cf,?_,K',fun t ht => ⟨te t ht,me t ht⟩,fun i => ⟨(pf i).1,(pf i).2.1⟩,?_⟩,hn,l2,init.1,init.2.1,init.2.2,?_⟩
  all_goals intro F h; rcases Set.mem_insert_iff.mp h with rfl | h
  all_goals first | exact ce | exact ⟨ef.1,ef.2.1⟩ | exact ef.2.2 | rw [Set.mem_singleton_iff] at h; subst F
  all_goals first | exact cb | exact ⟨bf.1,bf.2.1⟩ | exact bf.2.2
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 (merged upstream, inlined) -/
section

open Set
open scoped ContDiff Pointwise
namespace JetSlab
variable {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem sliceJets {F : ℝ × U → W} {T : ℝ} (hT : 0<T)
    (h : ContDiffOn ℝ ∞ F {p | p.1∈Icc (0:ℝ) T}) (k : ℕ) :
    ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2) {p | p.1∈Icc (0:ℝ) T} := by
  let S := {p : ℝ × U | p.1∈Icc (0:ℝ) T}
  have hs : UniqueDiffOn ℝ S := by
    have he : S = Icc 0 T ×ˢ (univ : Set U) := by ext; simp [S]
    rw [he]; exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  let i := ContinuousLinearMap.inr ℝ ℝ U
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F:=W) (fun _ : Fin k => i)
  apply (L.continuous.comp_continuousOn (h.continuousOn_iteratedFDerivWithin (m:=k) (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤)) hs)).congr
  rintro ⟨t,x⟩ ht
  let a : ℝ × U := (t,0)
  let V := {p : ℝ × U | p.1 ∈ Icc (-t) (T-t)}
  have hV : UniqueDiffOn ℝ V := by
    have he : V = Icc (-t) (T-t) ×ˢ (univ : Set U) := by ext; simp [V]
    rw [he]; exact (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ
  have he : i ⁻¹' V = univ := by ext y; simpa [i,V,ContinuousLinearMap.inr_apply] using (show -t ≤ 0 ∧ 0 ≤ T-t from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  have hg : ContDiffOn ℝ ∞ (fun p => F (a+p)) V := h.comp (contDiffOn_const.add contDiffOn_id) (by intro p hp; exact ⟨by dsimp [a]; linarith [hp.1],by dsimp [a]; linarith [hp.2]⟩)
  have hv : a +ᵥ V = S := by
    ext p
    change (∃ y ∈ V, a + y = p) ↔ _
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨by dsimp [a]; linarith [hy.1], by dsimp [a]; linarith [hy.2]⟩
    · intro hp; refine ⟨p-a, ⟨?_,?_⟩,by abel⟩ <;> dsimp [a] <;> linarith [hp.1,hp.2]
  have hh := i.iteratedFDerivWithin_comp_right hg hV (he ▸ uniqueDiffOn_univ) (x:=x) (by change -t ≤ 0 ∧ 0 ≤ T-t; constructor <;> linarith [ht.1,ht.2]) (i:=k) (by exact_mod_cast (le_top : (k:ℕ∞)≤⊤))
  rw [he,iteratedFDerivWithin_univ,iteratedFDerivWithin_comp_add_left,hv] at hh
  simpa [Function.comp_def,i,a,L,S,ContinuousLinearMap.inr_apply] using hh
end JetSlab
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let A := fun (d : Datum ι) (U : ℝ) (n : Solution ι) => (∀ i, ContDiffOn ℝ ∞ (n.f i) (densitySlab U)) ∧ ContDiffOn ℝ ∞ n.E (fieldSlab U) ∧ ContDiffOn ℝ ∞ n.B (fieldSlab U) ∧
  (∀ i, ∀ t ∈ Icc 0 U, ∀ z, 0 ≤ n.f i (t,z)) ∧
  (∀ F ∈ ({n.E,n.B} : Set Field), ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t∈Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)) ∧
  (∃ K : Set Phase, IsCompact K ∧ ∀ i, ∀ t ∈ Icc 0 U, tsupport (fun z => n.f i (t,z)) ⊆ K) ∧
  (∀ t∈Icc 0 U, (∀ i x p, derivWithin (fun r => n.f i (r,x,p)) (Icc 0 U) t + (∑ j, v p j * partialDeriv (fun y => n.f i (t,y,p)) x j) + (∑ j, ((P.charge i / (P.mass i * P.c^2)) • (n.E (t,x)+cross (v p) (n.B (t,x)))) j * partialDeriv (fun w => n.f i (t,x,w)) p j) = 0) ∧ (∀ x, derivWithin (fun r => n.E (r,x)) (Icc 0 U) t - curl (fun y => n.B (t,y)) x = -(∑ i, (P.charge i / P.ε₀) • ∫ p : Vec, n.f i (t,x,p) • v p)) ∧ (∀ x, derivWithin (fun r => n.B (r,x)) (Icc 0 U) t + curl (fun y => n.E (t,y)) x = 0) ∧ (∀ x, divergence (fun y => n.E (t,y)) x = ∑ i, (P.charge i / P.ε₀) * ∫ p : Vec, n.f i (t,x,p)) ∧ ∀ x, divergence (fun y => n.B (t,y)) x = 0) ∧
  (∀ i z, n.f i (0,z) = d.f₀ i z) ∧ (∀ x, n.E (0,x)=d.E₀ x) ∧ (∀ x, n.B (0,x)=d.B₀ x) ∧ ∀ F∈({n.E,n.B} : Set Field), ∀ k : ℕ, ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C
  let cap := fun (R U : ℝ) (s : Solution ι) => ∀ i, ∀ t∈Icc 0 U, ∀ x p, R<‖p‖ → s.f i (t,x,p)=0
  let low := fun (s : Solution ι) (U L M N : ℝ) =>
    (∀ t∈Icc 0 U, ∀ x, ‖s.E (t,x)‖≤L ∧ ‖s.B (t,x)‖≤L) ∧
    (∀ i, ∀ t∈Icc 0 U, ∀ z w : Phase, |s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖) ∧
    ∀ t∈Icc 0 U, ∀ x y, ‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖ ∧ ‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  ∀ d, Admissible P d → ∀ H R : ℝ, 0≤H → ∃ L≥0, ∃ M≥0, ∃ N≥0, ∀ U, 0<U → U≤H → ∀ s, A d U s → cap R U s → low s U L M N
def H2 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι),
  let I:=Icc (0:ℝ)
  let v:=fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹•p
  let pD:=partialDeriv
  let A:=fun (d:Datum ι) (U:ℝ) (n:Solution ι)=>(∀ i,ContDiffOn ℝ ∞ (n.f i) (densitySlab U))∧ContDiffOn ℝ ∞ n.E (fieldSlab U)∧ContDiffOn ℝ ∞ n.B (fieldSlab U)∧
  (∀ i,∀ t∈I U,∀ z,0≤n.f i (t,z))∧
  (∀ F∈({n.E,n.B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (I U)∧∀ t∈I U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈I U,tsupport (fun z=>n.f i (t,z)) ⊆ K)∧
  (∀ t∈I U,let dt:=fun (g:ℝ→Vec)=>derivWithin g (I U) t; (∀ i x p,derivWithin (fun r=>n.f i (r,x,p)) (I U) t+(∑ j,v p j*pD (fun y=>n.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2))•(n.E (t,x)+cross (v p) (n.B (t,x)))) j*pD (fun w=>n.f i (t,x,w)) p j)=0)∧(∀ x,dt (fun r=>n.E (r,x)) - curl (fun y=>n.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀)•∫ p:Vec,n.f i (t,x,p)•v p))∧(∀ x,dt (fun r=>n.B (r,x))+curl (fun y=>n.E (t,y)) x=0)∧(∀ x,divergence (fun y=>n.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,n.f i (t,x,p))∧∀ x,divergence (fun y=>n.B (t,y)) x=0)∧
  (∀ i z,n.f i (0,z)=d.f₀ i z)∧(∀ x,n.E (0,x)=d.E₀ x)∧(∀ x,n.B (0,x)=d.B₀ x)∧∀ F∈({n.E,n.B}:Set Field),∀ k:ℕ,∃ C:ℝ,∀ t∈I U,∀ x,‖iteratedFDeriv ℝ k (fun y=>F (t,y)) x‖≤C
  let cap:=fun (R U:ℝ) (s:Solution ι)=>∀ i,∀ t∈I U,∀ x p,R<‖p‖→s.f i (t,x,p)=0
  let low:=fun (s:Solution ι) (U L M N:ℝ)=>
    (∀ t∈I U,∀ x,‖s.E (t,x)‖≤L∧‖s.B (t,x)‖≤L)∧
    (∀ i,∀ t∈I U,∀ z w:Phase,|s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖)∧
    ∀ t∈I U,∀ x y,‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖∧‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  let f:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>∑ i,‖iteratedFDeriv ℝ 2 (fun w=>s.f i (t,w)) z‖
  let e:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>‖iteratedFDeriv ℝ 2 (fun y=>s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y=>s.B (t,y)) z.1‖
  ∀ d,Admissible P d→∀ H R:ℝ,0≤H→∀ L M N:ℝ,0≤L→0≤M→0≤N→∃ D≥0,∃ K≥0,∀ U,0<U→U≤H→∀ s,A d U s→cap R U s→low s U L M N→∀ g:ℝ→ℝ,Continuous g→(∀ r∈I U,∀ w,f s r w+e s r w≤g r)→∀ t∈I U,∀ z,f s t z≤D+K*(∫ r in I t,1+g r)
def H3 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι),
  let I:=Icc (0:ℝ)
  let v:=fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹•p
  let pD:=partialDeriv
  let A:=fun (d:Datum ι) (U:ℝ) (n:Solution ι)=>(∀ i,ContDiffOn ℝ ∞ (n.f i) (densitySlab U))∧ContDiffOn ℝ ∞ n.E (fieldSlab U)∧ContDiffOn ℝ ∞ n.B (fieldSlab U)∧
  (∀ i,∀ t∈I U,∀ z,0≤n.f i (t,z))∧
  (∀ F∈({n.E,n.B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (I U)∧∀ t∈I U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈I U,tsupport (fun z=>n.f i (t,z)) ⊆ K)∧
  (∀ t∈I U,let dt:=fun (g:ℝ→Vec)=>derivWithin g (I U) t; (∀ i x p,derivWithin (fun r=>n.f i (r,x,p)) (I U) t+(∑ j,v p j*pD (fun y=>n.f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2))•(n.E (t,x)+cross (v p) (n.B (t,x)))) j*pD (fun w=>n.f i (t,x,w)) p j)=0)∧(∀ x,dt (fun r=>n.E (r,x)) - curl (fun y=>n.B (t,y)) x= -(∑ i,(P.charge i/P.ε₀)•∫ p:Vec,n.f i (t,x,p)•v p))∧(∀ x,dt (fun r=>n.B (r,x))+curl (fun y=>n.E (t,y)) x=0)∧(∀ x,divergence (fun y=>n.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,n.f i (t,x,p))∧∀ x,divergence (fun y=>n.B (t,y)) x=0)∧
  (∀ i z,n.f i (0,z)=d.f₀ i z)∧(∀ x,n.E (0,x)=d.E₀ x)∧(∀ x,n.B (0,x)=d.B₀ x)∧∀ F∈({n.E,n.B}:Set Field),∀ k:ℕ,∃ C:ℝ,∀ t∈I U,∀ x,‖iteratedFDeriv ℝ k (fun y=>F (t,y)) x‖≤C
  let cap:=fun (R U:ℝ) (s:Solution ι)=>∀ i,∀ t∈I U,∀ x p,R<‖p‖→s.f i (t,x,p)=0
  let low:=fun (s:Solution ι) (U L M N:ℝ)=>
    (∀ t∈I U,∀ x,‖s.E (t,x)‖≤L∧‖s.B (t,x)‖≤L)∧
    (∀ i,∀ t∈I U,∀ z w:Phase,|s.f i (t,z)-s.f i (t,w)|≤M*‖z-w‖)∧
    ∀ t∈I U,∀ x y,‖s.E (t,y)-s.E (t,x)‖≤N*‖y-x‖∧‖s.B (t,y)-s.B (t,x)‖≤N*‖y-x‖
  let f:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>∑ i,‖iteratedFDeriv ℝ 2 (fun w=>s.f i (t,w)) z‖
  let e:=fun (s:Solution ι) (t:ℝ) (z:Phase)=>‖iteratedFDeriv ℝ 2 (fun y=>s.E (t,y)) z.1‖+‖iteratedFDeriv ℝ 2 (fun y=>s.B (t,y)) z.1‖
  ∀ d,Admissible P d→∀ H R:ℝ,0≤H→∀ L M N:ℝ,0≤L→0≤M→0≤N→∃ D≥0,∃ K≥0,∀ U,0<U→U≤H→∀ s,A d U s→cap R U s→low s U L M N→∀ g:ℝ→ℝ,Continuous g→(∀ r∈I U,∀ w,f s r w+e s r w≤g r)→∀ t∈I U,∀ z,e s t z≤D+K*(∫ r in I t,1+g r)
theorem main : H1 → H2 → H3 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro lo part field ι _ P v A cap d hd H R hH
  obtain ⟨L,hL,M,hM,N,hN,hlo⟩ := lo ι P d hd H R hH
  obtain ⟨a,ha,b,hb,hp⟩ := part ι P d hd H R hH L M N hL hM hN
  obtain ⟨c,hc,e,he,hf⟩ := field ι P d hd H R hH L M N hL hM hN
  refine ⟨a+c,add_nonneg ha hc,b+e,add_nonneg hb he,?_⟩
  intro U hU hUH s hs hR
  let f := fun (t : ℝ) (z : Phase) => ∑ i, ‖iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z‖
  let E := fun (t : ℝ) (x : Vec) => ‖iteratedFDeriv ℝ 2 (fun y => s.E (t,y)) x‖
  let B := fun (t : ℝ) (x : Vec) => ‖iteratedFDeriv ℝ 2 (fun y => s.B (t,y)) x‖
  refine ⟨fun t z => f t z+(E t z.1+B t z.1),?_,?_,?_⟩
  · intro t ht x F hF
    have hf0 : 0≤f t (x,0) := Finset.sum_nonneg fun i _ => norm_nonneg _
    rcases Set.mem_insert_iff.mp hF with rfl | hF
    · change E t x ≤ f t (x,0)+(E t x+B t x); linarith [show 0≤B t x from norm_nonneg _]
    · rw [Set.mem_singleton_iff] at hF; subst F
      change B t x ≤ f t (x,0)+(E t x+B t x); linarith [show 0≤E t x from norm_nonneg _]
  · obtain ⟨ff,_,_,_,_,⟨Q,hQ,hq⟩,_,_,_,_,jets⟩ := hs
    have hbound (i : ι) : ∃ C : ℝ, ∀ t∈Icc 0 U, ∀ z, ‖iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z‖≤C := by
      have hj := (JetSlab.sliceJets hU (ff i) 2).norm.mono (show Icc 0 U ×ˢ Q ⊆ _ from fun p hp => hp.1)
      obtain ⟨C,hC⟩ := (isCompact_Icc.prod hQ).bddAbove_image hj
      refine ⟨max 0 C,?_⟩; intro t ht z
      by_cases hz : z∈Q
      · exact (hC ⟨(t,z),⟨ht,hz⟩,rfl⟩).trans (le_max_right _ _)
      · have hh : iteratedFDeriv ℝ 2 (fun w => s.f i (t,w)) z = 0 := by
          by_contra hn; exact hz (hq i t ht (support_iteratedFDeriv_subset 2 hn))
        rw [hh,norm_zero]; exact le_max_left _ _
    choose C hC using hbound
    obtain ⟨X,hX⟩ := jets s.E (by simp) 2
    obtain ⟨Y,hY⟩ := jets s.B (by simp) 2
    refine ⟨max 0 ((∑ i, C i)+(X+Y)),le_max_left _ _,?_⟩
    intro t ht z
    exact (add_le_add (Finset.sum_le_sum fun i _ => hC i t ht z) (add_le_add (hX t ht z.1) (hY t ht z.1))).trans (le_max_right _ _)
  · intro g hg hgb t ht z
    have hlow := hlo U hU hUH s hs hR
    have A₁ := hp U hU hUH s hs hR hlow g hg hgb t ht z
    have A₂ := hf U hU hUH s hs hR hlow g hg hgb t ht z
    rw [add_mul]; exact (add_le_add A₁ A₂).trans_eq (by ring)
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
def H1 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι) (d:Datum ι),Admissible P d→
  let v:=fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let m:=fun i=>P.mass i*P.c
  let A:=fun (U:ℝ) (n:Solution ι)=>
   let E:=n.E; let B:=n.B; let f:=n.f
   ((∀ i,ContDiffOn ℝ ∞ (f i) (densitySlab U))∧ContDiffOn ℝ ∞ E (fieldSlab U)∧ContDiffOn ℝ ∞ B (fieldSlab U)∧
  (∀ i,∀ t∈Icc 0 U,∀ z,0≤f i (t,z))∧
  (∀ F∈({E,B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (Icc 0 U)∧∀ t∈Icc 0 U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
  (∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈Icc 0 U,tsupport (fun z=>f i (t,z)) ⊆ K)∧
  (∀ t,0≤t→t<U→(∀ i x p,derivWithin (fun r=>f i (r,x,p)) (Ici 0) t+(∑ j,v p j*partialDeriv (fun y=>f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (E (t,x)+cross (v p) (B (t,x)))) j*partialDeriv (fun w=>f i (t,x,w)) p j)=0)∧(∀ x,derivWithin (fun r=>E (r,x)) (Ici 0) t - curl (fun y=>B (t,y)) x=-(∑ i,(P.charge i/P.ε₀) • ∫ p:Vec,f i (t,x,p) • v p))∧(∀ x,derivWithin (fun r=>B (r,x)) (Ici 0) t+curl (fun y=>E (t,y)) x=0)∧(∀ x,divergence (fun y=>E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,f i (t,x,p))∧∀ x,divergence (fun y=>B (t,y)) x=0)∧
  (∀ i z,f i (0,z)=(m i)^3*d.f₀ i (z.1,m i • z.2))∧(∀ x,E (0,x)=d.E₀ x)∧∀ x,B (0,x)=P.c • d.B₀ x)∧∃ C:ℝ,∀ t∈Icc 0 U,∀ x,‖E (t,x)‖+‖B (t,x)‖≤C
  let q:=fun p:Vec=> Real.sqrt (1+‖p‖^2)
  ∀ H:ℝ,0≤H→∃ M>0,∃ A₁>0,∃ P₀ Q₀:ℝ,∀ T,0<T→T≤H→∀ s,A T s→∀ R,
    (∃ i,∃ t∈Icc 0 T,∃ x p,R<‖p‖∧s.f i (t,x,p)≠0)→
    ∃(V:(ι×Phase)→ℝ→Vec)(K:Set (ι×Phase)),∃ _:TopologicalSpace (ι×Phase),IsCompact K∧Continuous (fun w:ℝ×(ι×Phase)=>V w.2 w.1)∧(∀ z∈K,q (V z 0)≤Q₀)∧(∀ τ∈Ico 0 T,∀ k:ℕ,P₀≤(2:ℝ)^k→
    (∀ t∈Icc 0 τ,∀ z∈K,1024*q (V z t)≤(2:ℝ)^k)→
    ∀ z∈K,∀ (n:ℕ) (a b:ℝ),0≤a→a≤b→b≤τ→(∀ t∈Icc a b,(2:ℝ)^n/8≤q (V z t)∧q (V z t)≤8*(2:ℝ)^n)→‖V z b-V z a‖≤M*(2^k)*Real.sqrt (b-a)+A₁*(b-a)*(((2:ℝ)^k)^2*Real.log (2+2^k)/(2:ℝ)^n))∧∃ t∈Icc 0 T,∃ z∈K,R<q (V z t)
def H2 : Prop := ∀ (α:Type) [TopologicalSpace α] (V:α→ℝ→Vec) (K:Set α) (T R Q₀:ℝ),
  let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
  0<T→IsCompact K→ Continuous (fun w:ℝ×α=>V w.2 w.1)→(∀ z∈K,q (V z 0)≤Q₀)→(∃ t∈Icc 0 T,∃ z∈K,R<q (V z t))→
  ∃ Q:ℝ→ℝ,Q 0≤Q₀∧ContinuousOn Q (Ico 0 T)∧(∀ t∈Ico 0 T,∀ z∈K,q (V z t)≤Q t)∧(∀ t∈Ico 0 T,∃ z∈K,Q t=q (V z t))∧∃ u∈Ico 0 T,R≤Q u
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h hmax ι inst P d hd v m A q H hH
  obtain ⟨M,hM,B,hB,P₀,Q₀,h⟩ := h ι P d hd H hH
  refine ⟨M,hM,B,hB,P₀,Q₀,?_⟩
  intro T ht hTH s hs R hR
  obtain ⟨V,K,top,hK,hV,h₀,hi,he⟩ := h T ht hTH s hs R hR
  obtain ⟨Q,hQ,hc,hm,ha,hu⟩ := hmax _ V K T R Q₀ ht hK hV h₀ he
  exact ⟨V,K,Q,hQ,hc,fun z _ => (hV.comp (Continuous.prodMk_left z)).continuousOn,hm,ha,hi,hu⟩
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
def H1 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d → ∀ E B : Field, ContDiff ℝ ∞ E → ContDiff ℝ ∞ B →
  let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∃ s : Solution ι, (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧
  (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧
  (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧
  ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0
def H2 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  let ctl := fun (J : ℝ) (d : Datum ι) => (∀ i z, |d.f₀ i z|≤J) ∧ (∀ i z, d.f₀ i z≠0 → ‖z‖≤J) ∧ (∀ i z w, |d.f₀ i z-d.f₀ i w|≤J*‖z-w‖) ∧ ∀ F∈({d.E₀,d.B₀} : Set (Vec → Vec)), ∀ k≤2, ∀ x, ‖iteratedFDeriv ℝ k F x‖≤J
  ∀ J : ℝ,0≤J → ∃ T L N : ℝ,0<T ∧ T≤1 ∧ 0≤L ∧ 0≤N ∧ let I:=Icc 0 T; ∀ d,Admissible P d → ctl J d → let S := fun (s : Solution ι) (E B : Field) => (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧ (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧ ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g : ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L ∧ ‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖ ∧ ‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u : ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2) → (u 0).B=(fun p=>d.B₀ p.2) → (∀ n,S (u (n+1)) (u n).E (u n).B) → (∀ n i,∀ t∈I,∀ z : Phase,let r:=(u (n+1)).f i (t,z); |r|≤J ∧ (r≠0 → ‖z‖≤J+1)) ∧ G (fun n=>(u n).E) ∧ G (fun n=>(u n).B)
def H3 : Prop := ∀ (ι : Type) [Fintype ι] (P : Plasma ι),
let v := fun p : Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ (d : Datum ι),Admissible P d → ∀ T J L N : ℝ,0<T → T≤1 → 0≤L → 0≤N → let I:=Icc 0 T; let S := fun (s : Solution ι) (E B : Field) => (∀ i, ContDiff ℝ ∞ (s.f i)) ∧ ContDiff ℝ ∞ s.E ∧ ContDiff ℝ ∞ s.B ∧ (∀ i p, 0 ≤ s.f i p) ∧ CompactOnFiniteHorizons s ∧ TimeContinuousL2 s.E ∧ TimeContinuousL2 s.B ∧ (∀ i z,s.f i (0,z)=d.f₀ i z) ∧ (∀ x,s.E (0,x)=d.E₀ x) ∧ (∀ x,s.B (0,x)=d.B₀ x) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w))) ∧ (∀ i,ContDiff ℝ ∞ (fun p : ℝ×Vec => ∫ w : Vec,s.f i (p.1,p.2,w) • v w)) ∧ (∀ t,0≤t → ∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w : Vec,s.f i (t,x,w) • v w) ∧ fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x ∧ divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w : Vec,s.f i (t,x,w)) ∧ divergence (fun y=>s.B (t,y)) x=0) ∧ ∀ i t (z : Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g : ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L ∧ ‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖ ∧ ‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u : ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2) → (u 0).B=(fun p=>d.B₀ p.2) → (∀ n,S (u (n+1)) (u n).E (u n).B) → (∀ n i,∀ t∈I,∀ z : Phase,let r:=(u (n+1)).f i (t,z); |r|≤J ∧ (r≠0 → ‖z‖≤J+1)) → G (fun n=>(u n).E) ∧ G (fun n=>(u n).B) → let B := fun {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (g : ℕ→ℝ×V→W) => ∀ k : ℕ,∃ C : ℝ,∀ n,∀ t∈I,∀ x,‖iteratedFDeriv ℝ k (fun y=>g n (t,y)) x‖≤C; (∀ i,B (fun n=>(u (n+1)).f i)) ∧ B (fun n=>(u (n+1)).E) ∧ B (fun n=>(u (n+1)).B)
def H4 : Prop := ∀ (ι :Type) [Fintype ι] (P :Plasma ι),
let v := fun p :Vec => (Real.sqrt (1+‖p‖^2))⁻¹ • p
  ∀ (d :Datum ι),Admissible P d→∀ T J L N :ℝ,0<T→T≤1→0≤L→0≤N→let I:=Icc 0 T; let S := fun (s :Solution ι) (E B :Field) => (∀ i, ContDiff ℝ ∞ (s.f i))∧ContDiff ℝ ∞ s.E∧ContDiff ℝ ∞ s.B∧(∀ i p, 0 ≤ s.f i p)∧CompactOnFiniteHorizons s∧TimeContinuousL2 s.E∧TimeContinuousL2 s.B∧(∀ i z,s.f i (0,z)=d.f₀ i z)∧(∀ x,s.E (0,x)=d.E₀ x)∧(∀ x,s.B (0,x)=d.B₀ x)∧(∀ i,ContDiff ℝ ∞ (fun p :ℝ×Vec => ∫ w :Vec,s.f i (p.1,p.2,w)))∧(∀ i,ContDiff ℝ ∞ (fun p :ℝ×Vec => ∫ w :Vec,s.f i (p.1,p.2,w) • v w))∧(∀ t,0≤t→∀ x, fderiv ℝ s.E (t,x) (1,0)=curl (fun y=>s.B (t,y)) x-(∑ i,(P.charge i/P.ε₀) • ∫ w :Vec,s.f i (t,x,w) • v w)∧fderiv ℝ s.B (t,x) (1,0)= -curl (fun y=>s.E (t,y)) x∧divergence (fun y=>s.E (t,y)) x=∑ i,(P.charge i/P.ε₀)*(∫ w :Vec,s.f i (t,x,w))∧divergence (fun y=>s.B (t,y)) x=0)∧ ∀ i t (z :Phase), fderiv ℝ (s.f i) (t,z) (1,v z.2,(P.charge i/(P.mass i*P.c^2)) • (E (t,z.1)+cross (v z.2) (B (t,z.1))))=0; let G := fun (g :ℕ→Field) => ∀ n,∀ t∈I,∀ x y,‖g n (t,x)‖≤L∧‖g n (t,x)-g n (t,y)‖≤N*‖x-y‖∧‖g (n+1) (t,x)-g n (t,x)‖≤2*L*(1/2)^n; ∀ u :ℕ→Solution ι, (u 0).E=(fun p=>d.E₀ p.2)→(u 0).B=(fun p=>d.B₀ p.2)→(∀ n,S (u (n+1)) (u n).E (u n).B)→(∀ n i,∀ t∈I,∀ z :Phase,let r:=(u (n+1)).f i (t,z); |r|≤J∧(r≠0→‖z‖≤J+1))→G (fun n=>(u n).E)∧G (fun n=>(u n).B)→let w:=fun n=>u (n+1); ∃ s :Solution ι,(∀ i,TendstoUniformlyOn (fun n=>(w n).f i) (s.f i) atTop (densitySlab T))∧TendstoUniformlyOn (fun n=>(w n).E) (s.E) atTop (fieldSlab T)∧TendstoUniformlyOn (fun n=>(w n).B) (s.B) atTop (fieldSlab T)∧(∃ K :Set Phase,IsCompact K∧ ∀ n i,∀ t∈I,tsupport (fun z=>(w n).f i (t,z))⊆K)∧(∃ K :Set Phase,IsCompact K∧ ∀ i,∀ t∈I,tsupport (fun z=>s.f i (t,z))⊆K)∧(∀ i,∀ t∈I,∀ z,0 ≤ s.f i (t,z))∧(∀ F∈({s.E,s.B} :Set Field),∃ G :ℝ→Lp Vec 2 volume,ContinuousOn G I∧ ∀ t∈I,(G t :Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧(∀ i z,s.f i (0,z)=d.f₀ i z)∧(∀ x,s.E (0,x)=d.E₀ x)∧(∀ x,s.B (0,x)=d.B₀ x)
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro frozen coeff jets limit ι _ P v ctl J hJ
  obtain ⟨T,L,N,hT,h1,hL,hN,bounds⟩ := coeff ι P J hJ
  refine ⟨T,hT,?_⟩
  intro I d hd hc A
  let V := {q : Solution ι // ContDiff ℝ ∞ q.E ∧ ContDiff ℝ ∞ q.B}
  let seed : V := ⟨⟨fun i p=>d.f₀ i p.2,fun p=>d.E₀ p.2,fun p=>d.B₀ p.2⟩,hd.2.1.1.comp contDiff_snd,hd.2.2.1.1.comp contDiff_snd⟩
  let next (q : V) := (frozen ι P d hd q.1.E q.1.B q.2.1 q.2.2).choose
  have spec (q : V) := (frozen ι P d hd q.1.E q.1.B q.2.1 q.2.2).choose_spec
  let U : ℕ→V := Nat.rec seed (fun _ q=>⟨next q,(spec q).2.1,(spec q).2.2.1⟩)
  let u := fun n=>(U n).1
  have st n := spec (U n)
  obtain ⟨part,ctrl⟩ := bounds d hd hc u rfl rfl st
  obtain ⟨jf,je,jb⟩ := jets ι P d hd T J L N hT h1 hL hN u rfl rfl st part ctrl
  obtain ⟨s,f,e,b,K,K',aux⟩ := limit ι P d hd T J L N hT h1 hL hN u rfl rfl st part ctrl
  refine ⟨fun n=>u (n+1),s,fun i=>⟨fun n=>(st n).1 i,f i,jf i⟩,⟨fun n=>(st n).2.1,e,je⟩,⟨fun n=>(st n).2.2.1,b,jb⟩,K,K',?_,?_,aux⟩
  · intro n t ht x
    exact (st n).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht.1 x
  · intro n i t ht z
    exact (st (n+1)).2.2.2.2.2.2.2.2.2.2.2.2.2 i t z
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff Topology
noncomputable section
def H1 : Prop := ∀ (ι:Type) [Fintype ι] (P:Plasma ι) (d:Datum ι),Admissible P d→
let v:=fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹ • p
let m:=fun i=>P.mass i*P.c
let A:=fun (U:ℝ) (n:Solution ι)=>
let E:=n.E; let B:=n.B; let f:=n.f
((∀ i,ContDiffOn ℝ ∞ (f i) (densitySlab U))∧ContDiffOn ℝ ∞ E (fieldSlab U)∧ContDiffOn ℝ ∞ B (fieldSlab U)∧
(∀ i,∀ t∈Icc 0 U,∀ z,0≤f i (t,z))∧
(∀ F∈({E,B}:Set Field),∃ G:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn G (Icc 0 U)∧∀ t∈Icc 0 U,(G t:Vec→Vec)=ᵐ[volume] fun x=>F (t,x))∧
(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈Icc 0 U,tsupport (fun z=>f i (t,z)) ⊆ K)∧
(∀ t,0≤t→t<U→(∀ i x p,derivWithin (fun r=>f i (r,x,p)) (Ici 0) t+(∑ j,v p j*partialDeriv (fun y=>f i (t,y,p)) x j)+(∑ j,((P.charge i/(P.mass i*P.c^2)) • (E (t,x)+cross (v p) (B (t,x)))) j*partialDeriv (fun w=>f i (t,x,w)) p j)=0)∧(∀ x,derivWithin (fun r=>E (r,x)) (Ici 0) t - curl (fun y=>B (t,y)) x=-(∑ i,(P.charge i/P.ε₀) • ∫ p:Vec,f i (t,x,p) • v p))∧(∀ x,derivWithin (fun r=>B (r,x)) (Ici 0) t+curl (fun y=>E (t,y)) x=0)∧(∀ x,divergence (fun y=>E (t,y)) x=∑ i,(P.charge i/P.ε₀)*∫ p:Vec,f i (t,x,p))∧∀ x,divergence (fun y=>B (t,y)) x=0)∧
(∀ i z,f i (0,z)=(m i)^3*d.f₀ i (z.1,m i • z.2))∧(∀ x,E (0,x)=d.E₀ x)∧∀ x,B (0,x)=P.c • d.B₀ x)∧∃ C:ℝ,∀ t∈Icc 0 U,∀ x,‖E (t,x)‖+‖B (t,x)‖≤C
let q:=fun p:Vec=> Real.sqrt (1+‖p‖^2)
let J:=fun (V:ℝ→Vec)(τ M A P L c:ℝ)=>∀(n:ℕ)(a b:ℝ),0≤a→a≤b→b≤τ→(∀t∈Icc a b,q (V t)∈Icc ((2:ℝ)^n/8) (8*2^n))→‖V b-V a‖≤(M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))/c
∀ H≥0,∃ M>0,∃ A₁>0,∃ P₀ Q₀:ℝ,∀ T,0<T→T≤H→∀ s,A T s→∀ R,
(∃ i,∃ t∈Icc 0 T,∃ x p,R<‖p‖∧s.f i (t,x,p)≠0)→
∃(V:(ι×Phase)→ℝ→Vec)(K:Set (ι×Phase)),∃ _:TopologicalSpace (ι×Phase),IsCompact K∧Continuous (fun w:ℝ×(ι×Phase)=>V w.2 w.1)∧(∀ z∈K,q (V z 0)≤Q₀)∧(∃ C≥0,∀ z∈K,∀ a∈Icc 0 T,∀ b∈Icc 0 T,‖V z b-V z a‖≤C*|b-a|)∧(∀ τ∈Ico 0 T,∀ k:ℕ,let p:ℝ:=2^k;let j:=fun z=>J (V z) τ M A₁ p (Real.log (2+p));P₀≤p→(∀ t∈Icc 0 τ,∀ z∈K,1024*q (V z t)≤p)→(∀ z∈K,j z 1)→∀ z∈K,j z 2)∧∃ t∈Icc 0 T,∃ z∈K,R<q (V z t)
def H2 : Prop := ∀ (α:Type) (V:α→ℝ→Vec) (K:Set α) (T M A P L C:ℝ),let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let J:=fun (V:ℝ→Vec)(τ M A P L c:ℝ)=>∀(n:ℕ)(a b:ℝ),0≤a→a≤b→b≤τ→(∀t∈Icc a b,q (V t)∈Icc ((2:ℝ)^n/8) (8*2^n))→‖V b-V a‖≤(M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))/c;0≤T→0<M→0≤A→0<P→0≤L→0≤C→(∀z∈K,∀a∈Icc 0 T,∀b∈Icc 0 T,‖V z b-V z a‖≤C*|b-a|)→(∀τ∈Icc 0 T,(∀z∈K,J (V z) τ M A P L 1)→∀z∈K,J (V z) τ M A P L 2)→∀z∈K,J (V z) T M A P L 1
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h hboot ι inst P d hd v m A q H hH
  obtain ⟨M,hM,B,hB,P₀,Q₀,h⟩ := h ι P d hd H hH
  refine ⟨M,hM,B,hB,P₀,Q₀,?_⟩
  intro T ht hTH s hs R hR
  obtain ⟨V,K,top,hK,hV,h₀,⟨C,hC,hLip⟩,hi,he⟩ := h T ht hTH s hs R hR
  refine ⟨V,K,top,hK,hV,h₀,?_,he⟩
  intro τ hτ k hk hcap z hz n a b ha hab hb hband
  have hh := hboot _ V K τ M B (2^k) (Real.log (2+2^k)) C hτ.1 hM hB.le (by positivity) (Real.log_nonneg (by linarith [show (0:ℝ)≤2^k by positivity])) hC
    (fun z hz a ha b hb => hLip z hz a ⟨ha.1,ha.2.trans hτ.2.le⟩ b ⟨hb.1,hb.2.trans hτ.2.le⟩)
    (fun u hu => hi u ⟨hu.1,hu.2.trans_lt hτ.2⟩ k hk (fun t ht => hcap t ⟨ht.1,ht.2.trans hu.2⟩)) z hz n a b ha hab hb hband
  simpa only [div_one] using hh
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Reduction R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1 (merged upstream, inlined) -/
section

namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal
noncomputable section
def H1 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2)
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
∀ H:ℝ,∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x))→(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,(S.charge i/S.ε₀) • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
∀ i z a b I w,z∈tsupport (f i)→0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let V:=fun j y t=>(G j y t).2
let L:=Real.log (2+P)
(∀ j y,f j y≠0→∀ t∈J,1024*q (V j y t)≤P)→(∀ t∈Icc a b,q (V i z t)∈Icc (w/8) (8*w))→
(∀ j y,y∈tsupport (f j)→∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (V j y t)∈Icc (2^n/8) (8*2^n))→‖V j y b-V j y a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))→
let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let U:=fun t=>F t (G i z t)
let N:=∫⁻t in Icc a b,ENNReal.ofReal ‖k i • U t‖
N≤ENNReal.ofReal (C*Real.sqrt w*B)
def H2 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2)
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
∀ H D K:ℝ,0≤D→∃ C≥(0:ℝ),∀ M A:ℝ,1≤M→1≤A→∀ᶠ P:ℝ in atTop,1≤P→1≤Real.log (2+P)→
∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x))→(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,(S.charge i/S.ε₀) • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
∀ i z a b I w,z∈tsupport (f i)→0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let V:=fun j y t=>(G j y t).2
let L:=Real.log (2+P)
(∀ j y,f j y≠0→∀ t∈J,1024*q (V j y t)≤P)→(∀ t∈Icc a b,q (V i z t)∈Icc (w/8) (8*w))→
(∀ j y,y∈tsupport (f j)→∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (V j y t)∈Icc (2^n/8) (8*2^n))→‖V j y b-V j y a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))→
let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let U:=fun t=>F t (G i z t)
let N:=∫⁻t in Icc a b,ENNReal.ofReal ‖k i • U t‖
∀(ψ:ℝ→ℝ)(g:ℝ→Vec),(∃ l:NNReal,LipschitzWith l ψ)→(∀ t,|ψ t|≤1)→(∀ t∉Icc a b,ψ t=0∧deriv ψ t=0)→(∀ t∈Icc a b,|deriv ψ t|≤D/I)→ψ T=0→(∀ t∈Ioo 0 T,‖g t‖≤K)→
ENNReal.ofReal ‖∫t in Ioo 0 T,ψ t • (U t-g t)‖≤ENNReal.ofReal (4*Real.pi)⁻¹*(ENNReal.ofReal (C*B)+ENNReal.ofReal (C*w^(-1/2:ℝ))*N)
def H3 : Prop := ∀ (E B : Field) (f : ℝ×Phase→ℝ) (k T : ℝ), 0<T →
let J:=Icc 0 T
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let F:=fun t (z:Phase)=>k • (E (t,z.1)+cross (v z.2) (B (t,z.1)))
ContDiffOn ℝ ∞ f (densitySlab T) → ContDiffOn ℝ ∞ E (fieldSlab T) → ContDiffOn ℝ ∞ B (fieldSlab T) →
(∀t∈Ico 0 T,∀x p,derivWithin (fun r=>f (r,x,p)) (Ici 0) t+(∑ j,v p j*partialDeriv (fun y=>f (t,y,p)) x j)+(∑ j,(F t (x,p)) j*partialDeriv (fun w=>f (t,x,w)) p j)=0)→
(∃ C:ℝ,∀t∈J,∀x,‖E (t,x)‖+‖B (t,x)‖≤C)→
∃ G:Phase→ℝ→Phase,Continuous (fun w:ℝ×Phase=>G w.2 w.1)∧(∀z,G z 0=z)∧(∀t∈J,Function.Surjective (G · t))∧(∀z,∀t∈J,f (t,G z t)=f (0,z))∧(∀z,∀t∈J,HasDerivWithinAt (G z) (v (G z t).2,F t (G z t)) J t)∧∃ C≥(0:ℝ),∀z,∀a∈J,∀b∈J,‖(G z b).2-(G z a).2‖≤C*|b-a|
def H4 : Prop := ∀ (V F : ℝ→Vec) (T C M A P : ℝ),let L:=Real.log (2+P)
let q:=fun t=>Real.sqrt (1+‖V t‖^2)
let B:=fun (w I:ℝ)=>M*P*Real.sqrt I+A*I*(P^2*L/w)
0≤C→32≤M→1≤A→8*C≤M→16*C*M≤A→256*C^2≤A→1≤P→1≤L→
ContinuousOn V (Icc 0 T)→ ContinuousOn F (Icc 0 T)→(∀t∈Ioo 0 T,HasDerivAt V (F t) t)→
(∀ (n:ℕ) a b,0≤a→a≤b→b≤T→(∀t∈Icc a b,q t∈Icc ((2:ℝ)^n/8) (8*2^n))→‖V b-V a‖≤B (2^n) (b-a))→
∀ (n:ℕ) a b,let w:ℝ:=2^n;let I:=b-a;0≤a→a≤b→b≤T→1024*q a≤P→(∀t∈Icc a b,q t∈Icc (w/8) (8*w))→
(0<I→I≤1→I≤(w/P)^2→w≤P→∀(ψ:ℝ→ℝ),(∃ l:NNReal,LipschitzWith l ψ)→(∀t,|ψ t|≤1)→(∀t∉Icc a b,ψ t=0∧deriv ψ t=0)→(∀t∈Icc a b,|deriv ψ t|≤512/I)→ψ T=0→‖∫t in Ioo 0 T,ψ t • F t‖≤C*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w))→‖V b-V a‖≤B w I/2
open scoped Topology
set_option maxHeartbeats 2000000 in
private lemma continuousCross : Continuous (fun z : Vec × Vec => cross z.1 z.2) := by
  apply (show ContDiff ℝ 1 _ from ?_).continuous
  apply contDiff_euclidean.mpr
  intro i;fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0);fun_prop
private lemma continuousV : Continuous (fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹ • p) := by
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ (fun p=>(Real.sqrt_pos.2 (show 0 < 1+‖p‖^2 by positivity)).ne')).smul continuous_id
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hdir hres hflow hramp ι inst S d hd v m Ap q J H hH
  classical
  let k:=fun i=>S.charge i/(S.mass i*S.c^2)
  let f:=fun i (z:Phase)=>(m i)^3*d.f₀ i (z.1,m i • z.2)
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  let K:Set (ι×Phase):={z|z.2∈tsupport (f z.1)}
  have hK : IsCompact K := by
    have he : K = ⋃ i, (Prod.mk i) '' tsupport (f i) := by ext ⟨i,z⟩; simp [K]
    rw [he];apply isCompact_iUnion;intro i;apply IsCompact.image _ (Continuous.prodMk_right i)
    let e : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 (m i) (mul_ne_zero (S.mass_pos i).ne' S.c_pos.ne')))
    exact (((hd.1 i).2.1.comp_homeomorph e).smul_left (f:=fun _=>(m i)^3))
  have hq : Continuous (fun z:ι×Phase=>q z.2.2) := by dsimp [q]; fun_prop
  obtain ⟨Q,hQ⟩ := (hK.image hq).bddAbove
  obtain ⟨Ca,hCa,hdir⟩ := hdir ι S d hd H
  obtain ⟨Cr,hCr,hres⟩ := hres ι S d hd H 512 0 (by norm_num)
  let κ := Finset.univ.sup (fun i=>‖k i‖₊)
  let C := (κ:ℝ)*((4*Real.pi)⁻¹*(Cr+Cr*Ca))
  have hC : 0≤C := by dsimp [C];positivity
  let M:=32+8*C
  let A:=1+16*C*M+256*C^2
  have hm : 32≤M := by dsimp [M];linarith
  have hm' : 0≤M := by linarith
  have hA : 1≤A := by dsimp [A];nlinarith [mul_nonneg hC hm',sq_nonneg C]
  obtain ⟨P₁,h₁⟩ := Filter.eventually_atTop.mp (hres M A (by linarith) hA)
  obtain ⟨P₂,h₂⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_left _ 2 tendsto_id)).eventually (eventually_ge_atTop 1))
  refine ⟨M,by linarith,A,by linarith,max 1 (max P₁ P₂),Q,?_⟩
  intro T hT hTH s hs R ⟨i,t,ht,x,p,hRp,hne⟩
  obtain ⟨⟨hsf,hE,hB,hnn,hL,hcomp,heq,hfi,hEi,hBi⟩,hfield⟩ := hs
  choose G hG hinit hsur htr hode c hc hlip using fun i=>hflow s.E s.B (s.f i) (k i) T hT (hsf i) hE hB (fun t ht x p=>(heq t ht.1 ht.2).1 i x p) hfield
  let V:=fun (z:ι×Phase) t=>(G z.1 z.2 t).2
  have hV : Continuous (fun w:ℝ×(ι×Phase)=>V w.2 w.1) := by
    apply continuous_iff_continuousAt.mpr;intro w
    have hl : ∀ᶠ y:ℝ×(ι×Phase) in 𝓝 w,y.2.1=w.2.1 := (continuous_snd.fst.continuousAt : ContinuousAt (fun y:ℝ×(ι×Phase)=>y.2.1) w).eventually (show ∀ᶠ a in 𝓝 w.2.1,a=w.2.1 by simp [nhds_discrete])
    apply (((hG w.2.1).snd.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt).congr
    filter_upwards [hl] with y hy; dsimp [V];rw [hy]
  obtain ⟨z,hz⟩ := hsur i t ht (x,p)
  change G i z t=(x,p) at hz
  have ho : f i z≠0 := by change (m i)^3*d.f₀ i (z.1,m i • z.2)≠0; rw [←hfi,←htr i z t ht,hz];exact hne
  refine ⟨V,K,inferInstance,hK,hV,?_,⟨∑i,c i,Finset.sum_nonneg (fun i _=>hc i),?_⟩,?_,t,ht,(i,z),subset_tsupport _ ho,?_⟩
  · intro y hy;dsimp [V];rw [hinit];exact hQ ⟨y,hy,rfl⟩
  · intro y hy a ha b hb;exact (hlip y.1 y.2 a ha b hb).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _=>hc i) (Finset.mem_univ y.1)) (abs_nonneg _))
  · intro τ hτ j P inc hPmin hcap HB y hy n a b ha hab hb hband
    have hP:1≤P := (le_max_left _ _).trans hPmin
    have hP₁:P₁≤P := ((le_max_left _ _).trans (le_max_right _ _)).trans hPmin
    have hlog:=h₂ P (((le_max_right _ _).trans (le_max_right _ _)).trans hPmin)
    let L:=Real.log (2+P)
    let U:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
    let F:=fun t=>k y.1 • U t (G y.1 y.2 t)
    have sub:Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2.le
    have hV₀ : Continuous (fun t=>G y.1 y.2 t) := (hG y.1).comp (continuous_id.prodMk continuous_const)
    have hF : ContinuousOn F (Icc 0 τ) := by
      have hz : Continuous (fun t=>(t,(G y.1 y.2 t).1)) := continuous_id.prodMk hV₀.fst
      have he := hE.continuousOn.comp hz.continuousOn (fun t (ht:t∈Icc 0 τ)=>sub ht)
      have hb := hB.continuousOn.comp hz.continuousOn (fun t (ht:t∈Icc 0 τ)=>sub ht)
      dsimp [F,U];apply ContinuousOn.smul (continuousOn_const (c:=k y.1));apply he.add
      exact continuousCross.comp_continuousOn (((continuousV.comp hV₀.snd).continuousOn).prodMk hb)
    apply hramp (V y) F τ C M A P hC hm hA (by dsimp [M];linarith) (by dsimp [A];nlinarith [sq_nonneg C]) (by dsimp [A];nlinarith [mul_nonneg hC hm']) hP hlog hV₀.snd.continuousOn hF (fun t ht=>((hode y.1 y.2 t (sub ⟨ht.1.le,ht.2.le⟩)).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans hτ.2))).snd) (fun n a b ha hab hb hband=>by simpa only [div_one] using HB y hy n a b ha hab hb hband) n a b ha hab hb (hcap a ⟨ha,hab.trans hb⟩ y hy) hband
    intro hI hI1 hIP hwP ψ hl hψ hout hdψ hψT
    let w:ℝ:=2^n;let I:=b-a
    have hw:1≤w := one_le_pow₀ (by norm_num)
    have hpre := fun i z (t:ℝ) (ht:t∈Icc 0 τ) =>(hode i z t (sub ht)).mono sub
    have htest := fun i z (t:ℝ) (ht:t∈Icc 0 τ) => (htr i z t (sub ht)).trans (hfi i z)
    have hcomp' : ∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈Icc 0 τ,tsupport (fun z=>s.f i (t,z))⊆K := by obtain ⟨K,hK,h⟩:=hcomp;exact ⟨K,hK,fun i t ht=>h i t (sub ht)⟩
    have hfields : ∀e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab τ)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h (Icc 0 τ)∧∀t∈Icc 0 τ,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x) := by
      intro e he;obtain ⟨h,hh,h'⟩:=hL e he;refine ⟨?_,h,hh.mono sub,fun t ht=>h' t (sub ht)⟩;rcases Set.mem_insert_iff.mp he with rfl|he
      · exact hE.mono (fun _ ht=>sub ht)
      · obtain rfl:=Set.mem_singleton_iff.mp he;exact hB.mono (fun _ ht=>sub ht)
    have htransport := fun i z (hz:f i z≠0) t (ht:t∈Icc 0 τ)=>hcap t ht (i,z) (subset_tsupport _ hz)
    have hboot := fun i z (hz:z∈tsupport (f i)) n a b ha hab hb hband=>le_trans (HB (i,z) hz n a b ha hab hb hband) (le_of_eq (div_one _))
    have hd := hdir M A P (by linarith) hA hP hlog s τ G hτ.1 (hτ.2.le.trans hTH) hinit hpre (fun i t ht=>hsur i t (sub ht)) htest (fun i=>(hsf i).mono (fun _ ht=>sub ht)) hcomp' hfields (fun x=>⟨hEi x,hBi x⟩) (fun t ht x=>⟨(heq t ht.1 (ht.2.trans hτ.2)).2.1 x,(heq t ht.1 (ht.2.trans hτ.2)).2.2.1 x⟩) y.1 y.2 a b I w hy ha hb hab hI hI1 le_rfl hw hwP hIP htransport hband hboot
    have hr := h₁ P hP₁ hP hlog s τ G hτ.1 (hτ.2.le.trans hTH) hinit hpre (fun i t ht=>hsur i t (sub ht)) htest (fun i=>(hsf i).mono (fun _ ht=>sub ht)) hcomp' hfields (fun x=>⟨hEi x,hBi x⟩) (fun t ht x=>⟨(heq t ht.1 (ht.2.trans hτ.2)).2.1 x,(heq t ht.1 (ht.2.trans hτ.2)).2.2.1 x⟩) y.1 y.2 a b I w hy ha hb hab hI hI1 le_rfl hw hwP hIP htransport hband hboot ψ (fun _=>0) hl hψ hout hdψ hψT (fun _ _=>by simp)
    simp only [sub_zero] at hr
    let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
    have hB : 0≤B := by dsimp [B,L];positivity
    have hw0 : 0<w := zero_lt_one.trans_le hw
    have hwc : w^(-1/2:ℝ)*Real.sqrt w=1 := by rw [Real.sqrt_eq_rpow,←Real.rpow_add hw0];norm_num
    let u:=fun t=>U t (G y.1 y.2 t)
    have hu: ‖∫t in Ioo 0 τ,ψ t • u t‖ ≤ ((4*Real.pi)⁻¹*(Cr+Cr*Ca))*B := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      apply hr.trans;apply (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl hd))).trans_eq
      rw [←ENNReal.ofReal_mul (by positivity : 0≤Cr*w^(-1/2:ℝ)),←ENNReal.ofReal_add (by positivity : 0≤Cr*B) (by positivity),←ENNReal.ofReal_mul (by positivity : 0≤(4*Real.pi)⁻¹)]
      congr 1;change (4*Real.pi)⁻¹*(Cr*B+Cr*w^(-1/2:ℝ)*(Ca*Real.sqrt w*B))=_
      calc
        _=(4*Real.pi)⁻¹*(Cr*B+Cr*Ca*(w^(-1/2:ℝ)*Real.sqrt w)*B) := by ring
        _=_ := by rw [hwc];ring
    change ‖∫t in Ioo 0 τ,ψ t • (k y.1 • u t)‖≤C*B
    simp_rw [smul_comm (ψ _) (k y.1)];rw [integral_smul,norm_smul,Real.norm_eq_abs];dsimp only [C];rw [mul_assoc]
    exact mul_le_mul (Finset.le_sup (f:=fun i=>‖k i‖₊) (Finset.mem_univ y.1) : ‖k y.1‖₊ ≤ κ) hu (norm_nonneg _) κ.coe_nonneg
  · dsimp [V];rw [hz];apply hRp.trans;dsimp [q];nlinarith [Real.sq_sqrt (by positivity : 0≤1+‖p‖^2),Real.sqrt_nonneg (1+‖p‖^2)]
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

end


/-! ## Leaves and assembly -/


/-! ### Step R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

section
noncomputable section
namespace Limits
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Pointwise RealInnerProductSpace
abbrev Vec := EuclideanSpace ℝ (Fin 3)

abbrev Phase := Vec × Vec

abbrev Particle := ℝ × Phase → ℝ

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)

def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)

def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v

lemma q_pos (v : Vec) : 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)

lemma q_sq (v : Vec) : q v ^ 2 = 1 + ‖v‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

lemma norm_lt_q (v : Vec) : ‖v‖ < q v := by
  have hp := q_pos v
  have hs := q_sq v
  nlinarith [sq_nonneg ‖v‖, norm_nonneg v]

lemma norm_velocity_lt_one (v : Vec) : ‖velocity v‖ < 1 := by
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)

lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id

lemma compactSupport_of_zero_off {W : Type*} [Zero W]
    {K : Set Vec} {g : Vec → W} (hK : IsCompact K)
    (hz : ∀ v ∉ K, g v = 0) : HasCompactSupport g := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)

def LocalParticleBound (T A R P : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, ∀ x v : Vec, |f (t,x,v)|≤A ∧
    (f (t,x,v)≠0 → ‖x‖≤R ∧ ‖v‖≤P)

def CurvatureBound {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U → W) (C : ℝ) : Prop :=
  ∀ x h, ‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤C*‖h‖^2

lemma taylor_remainder_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) (x y : U) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖≤H*‖y-x‖^2 := by
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f:=f) (φ:=fderiv ℝ f x) (C:=H*‖y-x‖) (fun z _ => hf z)
    (fun z hz => (hD x z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hz) hH))
    (show x∈closedBall x ‖y-x‖ by simp)
    (show y∈closedBall x ‖y-x‖ by simp only [mem_closedBall,dist_eq_norm,le_refl])
  exact h.trans_eq (by ring)

lemma curvature_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) : CurvatureBound f (2*H) := by
  intro x v
  have hp := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x+v)
  have hm := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x-v)
  simp only [add_sub_cancel_left,sub_sub_cancel_left,norm_neg,map_neg] at hp hm
  have he : f (x+v)+f (x-v)-(2:ℝ) • f x =
      (f (x+v)-f x-fderiv ℝ f x v)+(f (x-v)-f x+fderiv ℝ f x v) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add hp (by simpa only [sub_neg_eq_add] using hm))).trans_eq (by ring)

lemma CurvatureBound.add {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x+g x) (H+K) := by
  intro x v
  have he : f (x+v)+g (x+v)+(f (x-v)+g (x-v))-(2:ℝ) • (f x+g x)=
      (f (x+v)+f (x-v)-(2:ℝ) • f x)+(g (x+v)+g (x-v)-(2:ℝ) • g x) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (hf x v) (hg x v))).trans_eq (by ring)

lemma CurvatureBound.neg {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hf : CurvatureBound f H) : CurvatureBound (fun x => -f x) H := by
  intro x v
  simpa only [← neg_add,smul_neg,neg_sub_neg,norm_sub_rev] using hf x v

lemma CurvatureBound.sub {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x-g x) (H+K) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma curvature_of_second_derivative_bound {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : ContDiff ℝ ∞ f) {H : ℝ} (hH : 0≤H)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖≤H) : CurvatureBound f (2*H) := by
  apply curvature_of_fderiv_lipschitz (hf.differentiable (by simp)) hH
  intro x y
  apply (convex_univ : Convex ℝ (univ : Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf.fderiv_right (by decide : (1:ℕ∞ω)+1≤∞)).differentiable (by norm_num) z) _ (mem_univ _) (mem_univ _)
  intro z _
  simpa only [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using hb z

lemma CurvatureBound.taylor {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (x v : U) :
    ‖f (x+v)-f x-fderiv ℝ f x v‖≤H*‖v‖^2 := by
  let q : ℕ → W := fun n => (2:ℝ)^n • (f (x+(1/2:ℝ)^n • v)-f x)
  have hD : HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
    have hd := (hf (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v))
    simpa only [zero_smul,add_zero,one_smul,zero_add,Function.comp_def,Pi.add_apply,id_eq] using hd
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall (fun n => by simp only [mem_Ioi]; positivity)⟩
  have hq : Tendsto q atTop (𝓝 (fderiv ℝ f x v)) := by
    simpa [Function.comp_def,q,← inv_pow] using hD.tendsto_slope_zero_right.comp hp
  have hb (n : ℕ) : dist (q n) (q (n+1))≤(H*‖v‖^2/2)*(1/2:ℝ)^n := by
    let r : ℝ := (1/2:ℝ)^n
    have hr : 0≤r := by dsimp [r]; positivity
    have hn : 0≤(2:ℝ)^n := by positivity
    have hinv : (2:ℝ)^n*r=1 := by dsimp [r]; rw [← mul_pow]; norm_num
    have hcent := hc (x+(r/2) • v) ((r/2) • v)
    rw [show (x+(r/2) • v)+(r/2) • v=x+r • v by module,
      show (x+(r/2) • v)-(r/2) • v=x by module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤r/2)] at hcent
    have he : q n-q (n+1)=(2:ℝ)^n • (f (x+r • v)+f x-(2:ℝ) • f (x+(r/2) • v)) := by
      dsimp only [q]
      rw [pow_succ,pow_succ]
      change (2:ℝ)^n • (f (x+r • v)-f x)-((2:ℝ)^n*2) • (f (x+(r*(1/2)) • v)-f x)=_
      rw [show r*(1/2)=r/2 by ring]
      module
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left hcent hn).trans
    have heq : (2:ℝ)^n*(H*(r/2*‖v‖)^2)=(H*‖v‖^2/4)*r := by
      calc
        _ = (H*‖v‖^2/4)*((2:ℝ)^n*r)*r := by ring
        _ = _ := by rw [hinv]; ring
    rw [heq]
    change (H*‖v‖^2/4)*r≤(H*‖v‖^2/2)*r
    gcongr
    nlinarith [mul_nonneg hH (sq_nonneg ‖v‖)]
  have hh := dist_le_of_le_geometric_of_tendsto₀ (r:=(1/2:ℝ)) (C:=H*‖v‖^2/2) (by norm_num) hb hq
  simpa only [q,pow_zero,one_smul,dist_eq_norm,show (H*‖v‖^2/2)/(1-(1/2:ℝ))=H*‖v‖^2 by ring] using hh

lemma fderiv_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H ε δ : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖f x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x‖≤2*ε/δ+H*δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hv' : ‖v‖≤1 := hv.le
  have ht := hc.taylor hH hf x (δ • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,map_smul] at ht
  have hb' : ‖f (x+δ • v)-f x‖≤2*ε := (norm_sub_le _ _).trans (by linarith [hb (x+δ • v),hb x])
  have hD : δ*‖fderiv ℝ f x v‖≤2*ε+H*δ^2 := by
    have hh := norm_sub_le (f (x+δ • v)-f x) (f (x+δ • v)-f x-δ • fderiv ℝ f x v)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at hh
    have hv2 : ‖v‖^2≤1 := by nlinarith [norm_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0≤H*δ^2 by positivity)]
  have hD' : ‖fderiv ℝ f x v‖≤2*ε/δ+H*δ := by
    have hD' : ‖fderiv ℝ f x v‖≤(2*ε+H*δ^2)/δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith [hD])
    convert hD' using 1
    field_simp
  simpa only [div_one] using hD'

lemma fderiv_difference_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H ε δ : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfc : CurvatureBound f H) (hgc : CurvatureBound g H) (hH : 0≤H)
    (hfg : ∀ x, ‖f x-g x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x-fderiv ℝ g x‖≤2*ε/δ+2*H*δ := by
  have hb := fderiv_bound_of_curvature (hfc.sub hgc) (add_nonneg hH hH) (hf.sub hg) hfg hε hδ x
  change ‖fderiv ℝ (f-g) x‖≤_ at hb
  rwa [fderiv_sub (hf x) (hg x),← two_mul H] at hb

lemma uniform_spatial_derivative_limit {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → X × U → W} {f : X × U → W} {S : Set X} {H : ℝ} (hH : 0≤H)
    (hF : ∀ n, ∀ t∈S, Differentiable ℝ (fun x => F n (t,x)))
    (hc : ∀ n, ∀ t∈S, CurvatureBound (fun x => F n (t,x)) H)
    (hlim : TendstoUniformlyOn F f atTop {p | p.1∈S}) :
    ∃ D : X × U → (U →L[ℝ] W),
      TendstoUniformlyOn (fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2) D atTop {p | p.1∈S} ∧
      ∀ t∈S, ∀ x, HasFDerivAt (fun x => f (t,x)) (D (t,x)) x := by
  let DF : ℕ → X × U → (U →L[ℝ] W) := fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2
  have huc : UniformCauchySeqOn DF atTop {p | p.1∈S} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let δ := ε/(8*(H+1))
    let η := ε*δ/8
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨K,hK⟩ := Metric.uniformCauchySeqOn_iff.mp hlim.uniformCauchySeqOn η hη
    refine ⟨K,?_⟩
    intro m hm n hn p hp
    have hh := fderiv_difference_bound_of_curvature (hF m p.1 hp) (hF n p.1 hp)
      (hc m p.1 hp) (hc n p.1 hp) hH
      (fun x => (show ‖F m (p.1,x)-F n (p.1,x)‖<η by simpa only [dist_eq_norm] using hK m hm n hn (p.1,x) hp).le)
      hη.le hδ p.2
    rw [dist_eq_norm]
    apply hh.trans_lt
    have hd : δ*(8*(H+1))=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
    have he : 2*η/δ=ε/4 := by dsimp [η]; field_simp; ring
    rw [he]
    nlinarith [mul_nonneg hH hδ.le]
  have hpoint (p : X × U) : ∃ a : U →L[ℝ] W, p.1∈S → Tendsto (fun n => DF n p) atTop (𝓝 a) := by
    by_cases hp : p.1∈S
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq hp)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose D hD using hpoint
  have hdlim := huc.tendstoUniformlyOn_of_tendsto (fun p hp => hD p hp)
  refine ⟨D,hdlim,?_⟩
  intro t ht x
  have hds : TendstoUniformly (fun n x => DF n (t,x)) (fun x => D (t,x)) atTop := by
    simpa only [Function.comp_def,preimage_ofPred_eq,ht,ofPred_true,tendstoUniformlyOn_univ] using hdlim.comp (fun x : U => (t,x))
  exact hasFDerivAt_of_tendstoUniformly hds (fun n x => (hF n t ht x).hasFDerivAt)
    (fun x => hlim.tendsto_at (x:=(t,x)) ht) x

lemma uniform_compact_moment {X W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → X → Vec → ℝ} {f : X → Vec → ℝ} {S : Set X} {P : ℝ}
    (hF : ∀ n, ∀ p∈S, Continuous (F n p)) (hf : ∀ p∈S, Continuous (f p))
    (hSF : ∀ n, ∀ p∈S, ∀ v : Vec, P<‖v‖ → F n p v=0)
    (hSf : ∀ p∈S, ∀ v : Vec, P<‖v‖ → f p v=0)
    (hlim : TendstoUniformlyOn (fun n (p : X × Vec) => F n p.1 p.2)
      (fun p => f p.1 p.2) atTop {p | p.1∈S})
    {ψ : Vec → W} (hψ : Continuous ψ) (hbψ : ∀ v, ‖ψ v‖≤1) :
    TendstoUniformlyOn (fun n p => ∫ v, F n p v • ψ v) (fun p => ∫ v, f p v • ψ v) atTop S := by
  let K := closedBall (0:Vec) P
  have hK : IsCompact K := isCompact_closedBall _ _
  have hkiF (n : ℕ) (p : X) (hp : p∈S) : HasCompactSupport (F n p) :=
    compactSupport_of_zero_off hK (fun v hv => hSF n p hp v (by simpa only [K,mem_closedBall_zero_iff,not_le] using hv))
  have hkif (p : X) (hp : p∈S) : HasCompactSupport (f p) :=
    compactSupport_of_zero_off hK (fun v hv => hSf p hp v (by simpa only [K,mem_closedBall_zero_iff,not_le] using hv))
  have hiF (n : ℕ) (p : X) (hp : p∈S) : Integrable (fun v => F n p v • ψ v) :=
    ((hF n p hp).smul hψ).integrable_of_hasCompactSupport (hkiF n p hp).smul_right
  have hif (p : X) (hp : p∈S) : Integrable (fun v => f p v • ψ v) :=
    ((hf p hp).smul hψ).integrable_of_hasCompactSupport (hkif p hp).smul_right
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(volume.real K+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn p hp
  rw [dist_eq_norm,← integral_sub (hif p hp) (hiF n p hp)]
  have he : (∫ v in K, f p v • ψ v-F n p v • ψ v)=∫ v, f p v • ψ v-F n p v • ψ v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    have hv' : P<‖v‖ := by simpa only [K,mem_closedBall_zero_iff,not_le] using hv
    simp [hSf p hp v hv',hSF n p hp v hv']
  rw [← he]
  have hb : ∀ v∈K, ‖f p v • ψ v-F n p v • ψ v‖≤δ := by
    intro v hv
    have hh := hn (p,v) hp
    rw [dist_eq_norm,Real.norm_eq_abs] at hh
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hh.le (hbψ v) (norm_nonneg _) hδ.le).trans_eq (mul_one δ)
  apply (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hb).trans_lt
  have hd : δ*(volume.real K+1)=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma continuous_velocity_slice {f : Particle} {T t : ℝ}
    (hf : ContinuousOn f {p | p.1∈Icc 0 T}) (ht : t∈Icc 0 T) (x : Vec) :
    Continuous (fun v => f (t,x,v)) := by
  apply continuousOn_univ.mp
  apply hf.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
  exact fun _ _ => ht

lemma uniform_source_moments {f : ℕ → Particle} {g : Particle} {T A R P : ℝ}
    (hf : ∀ n, ContinuousOn (f n) {p | p.1∈Icc 0 T})
    (hg : ContinuousOn g {p | p.1∈Icc 0 T})
    (hbF : ∀ n, LocalParticleBound T A R P (f n)) (hbG : LocalParticleBound T A R P g)
    (hl : TendstoUniformlyOn f g atTop {p | p.1∈Icc 0 T}) :
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => rho (fun z => f n (p.1,z)) p.2)
      (fun p => rho (fun z => g (p.1,z)) p.2) atTop {p | p.1∈Icc 0 T} ∧
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => current (fun z => f n (p.1,z)) p.2)
      (fun p => current (fun z => g (p.1,z)) p.2) atTop {p | p.1∈Icc 0 T} := by
  have hcF (n : ℕ) (p : ℝ × Vec) (hp : p.1∈Icc 0 T) : Continuous (fun v => f n (p.1,p.2,v)) :=
    continuous_velocity_slice (hf n) hp p.2
  have hcG (p : ℝ × Vec) (hp : p.1∈Icc 0 T) : Continuous (fun v => g (p.1,p.2,v)) :=
    continuous_velocity_slice hg hp p.2
  have hsF (n : ℕ) (p : ℝ × Vec) (hp : p.1∈Icc 0 T) (v : Vec) (hv : P<‖v‖) : f n (p.1,p.2,v)=0 := by
    by_contra hn
    exact (not_le_of_gt hv) ((hbF n p.1 hp p.2 v).2 hn).2
  have hsG (p : ℝ × Vec) (hp : p.1∈Icc 0 T) (v : Vec) (hv : P<‖v‖) : g (p.1,p.2,v)=0 := by
    by_contra hn
    exact (not_le_of_gt hv) ((hbG p.1 hp p.2 v).2 hn).2
  have hl' := hl.comp (fun p : (ℝ × Vec) × Vec => (p.1.1,p.1.2,p.2))
  have hr := uniform_compact_moment hcF hcG hsF hsG hl' (continuous_const (y:=(1:ℝ))) (fun v => by norm_num)
  have hj := uniform_compact_moment hcF hcG hsF hsG hl' (contDiff_velocity (k:=1)).continuous
    (fun v => (norm_velocity_lt_one v).le)
  constructor
  · convert hr using 1; simp only [smul_eq_mul,mul_one,rho]; rfl
  · exact hj

lemma hasFDerivWithinAt_uniform_limit_convex {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℕ → U → W} {DF : ℕ → U → (U →L[ℝ] W)}
    {f : U → W} {D : U → (U →L[ℝ] W)} {S : Set U}
    (hS : Convex ℝ S) (hcont : ContinuousOn D S)
    (hder : ∀ n, ∀ x∈S, HasFDerivWithinAt (F n) (DF n x) S x)
    (hD : TendstoUniformlyOn DF D atTop S)
    (hf : ∀ x∈S, Tendsto (fun n => F n x) atTop (𝓝 (f x))) {x : U} (hx : x∈S) :
    HasFDerivWithinAt f (D x) S x := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hcont x hx) (ε/2) (by positivity)
  have hunif := Metric.tendstoUniformlyOn_iff.mp hD (ε/2) (by positivity)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ),self_mem_nhdsWithin] with y hy hyS
  apply le_of_tendsto (((hf y hyS).sub (hf x hx)).sub tendsto_const_nhds).norm
  filter_upwards [hunif] with n hn
  apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hder n z hz.2).mono inter_subset_right) _
    ((convex_ball _ _).inter hS) ⟨mem_ball_self hδ,hx⟩ ⟨hy,hyS⟩
  intro z hz
  have ha := hn z hz.2
  have hb := hnear hz.2 hz.1
  rw [dist_eq_norm,norm_sub_rev] at ha
  rw [dist_eq_norm] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (D z) _).trans (by linarith)

def curlMap : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  ({ toFun := fun A => WithLp.toLp 2 ![A (basis 1) 2-A (basis 2) 1,
        A (basis 2) 0-A (basis 0) 2,A (basis 0) 1-A (basis 1) 0]
     map_add' := by intro A B; ext i; fin_cases i <;> simp <;> ring
     map_smul' := by intro r A; ext i; fin_cases i <;> simp <;> ring } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] Vec).toContinuousLinearMap

lemma curl_eq_curlMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    curl g x=curlMap (fderiv ℝ g x) := by
  have hi (i j : Fin 3) : spatialPartial (fun y => g y i) x j=(fderiv ℝ g x (basis j)) i := by
    have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
    change HasFDerivAt (fun y => g y i) _ x at hh
    rw [spatialPartial,hh.fderiv]
    rfl
  ext i
  fin_cases i <;> simp [curl,curlMap,hi]

def divMap : (Vec →L[ℝ] Vec) →L[ℝ] ℝ :=
  ({ toFun := fun A => ∑ i : Fin 3, A (basis i) i
     map_add' := by intro A B; simp [Finset.sum_add_distrib]
     map_smul' := by intro r A; simp [Finset.mul_sum] } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] ℝ).toContinuousLinearMap

lemma divergence_eq_divMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    divergence g x=divMap (fderiv ℝ g x) := by
  change (∑ i : Fin 3, spatialPartial (fun y => g y i) x i)=∑ i : Fin 3, (fderiv ℝ g x) (basis i) i
  apply Finset.sum_congr rfl
  intro i hi
  have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
  change HasFDerivAt (fun y => g y i) _ x at hh
  rw [spatialPartial,hh.fderiv]
  rfl

lemma fderiv_spatial_slice {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} (hF : Differentiable ℝ F) (p : ℝ × U) :
    fderiv ℝ (fun x => F (p.1,x)) p.2=(fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ U) :=
  ((hF p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

def assembleDerivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Dt : W) (Dx : U →L[ℝ] W) : (ℝ × U) →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ ℝ U).smulRight Dt+Dx.comp (ContinuousLinearMap.snd ℝ ℝ U)

lemma fderiv_eq_assemble {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} (hF : Differentiable ℝ F) (p : ℝ × U) :
    fderiv ℝ F p=assembleDerivative (fderiv ℝ F p (1,0)) (fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  rw [fderiv_spatial_slice hF]
  apply ContinuousLinearMap.ext
  intro z
  change fderiv ℝ F p z=z.1 • fderiv ℝ F p (1,0)+fderiv ℝ F p (0,z.2)
  rw [← map_smul,← map_add]
  congr 1
  ext <;> simp

lemma uniform_assembleDerivative {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → X → W} {D : ℕ → X → (U →L[ℝ] W)}
    {a : X → W} {d : X → (U →L[ℝ] W)} {S : Set X}
    (hA : TendstoUniformlyOn A a atTop S) (hD : TendstoUniformlyOn D d atTop S) :
    TendstoUniformlyOn (fun n x => assembleDerivative (A n x) (D n x))
      (fun x => assembleDerivative (a x) (d x)) atTop S := by
  have ha := ((ContinuousLinearMap.smulRightL ℝ (ℝ × U) W (ContinuousLinearMap.fst ℝ ℝ U)).uniformContinuous).comp_tendstoUniformlyOn hA
  have hd := (((ContinuousLinearMap.compL ℝ (ℝ × U) U W).flip (ContinuousLinearMap.snd ℝ ℝ U)).uniformContinuous).comp_tendstoUniformlyOn hD
  exact ha.add hd

lemma c1_slab_uniform_derivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {D : ℝ × U → ((ℝ × U) →L[ℝ] W)} {T : ℝ}
    (hT : 0<T) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hf : TendstoUniformlyOn F f atTop {p | p.1∈Icc 0 T})
    (hD : TendstoUniformlyOn (fun n p => fderiv ℝ (F n) p) D atTop {p | p.1∈Icc 0 T}) :
    ContDiffOn ℝ 1 f {p | p.1∈Icc 0 T} ∧
      ∀ p, p.1∈Icc 0 T → HasFDerivWithinAt f (D p) {p | p.1∈Icc 0 T} p := by
  have he : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
  have hconv : Convex ℝ {p : ℝ × U | p.1∈Icc 0 T} := by rw [he]; exact (convex_Icc (𝕜:=ℝ) 0 T).prod (convex_univ : Convex ℝ (univ : Set U))
  have hu : UniqueDiffOn ℝ {p : ℝ × U | p.1∈Icc 0 T} := by rw [he]; exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hDc : ContinuousOn D {p | p.1∈Icc 0 T} := hD.continuousOn
    (Frequently.of_forall fun n => ((hF n).continuous_fderiv (by simp)).continuousOn)
  have hd (p : ℝ × U) (hp : p.1∈Icc 0 T) := hasFDerivWithinAt_uniform_limit_convex hconv hDc
    (fun n q hq => (((hF n).differentiable (by simp)) q).hasFDerivAt.hasFDerivWithinAt)
    hD (fun q hq => hf.tendsto_at hq) hp
  refine ⟨?_,hd⟩
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n:=0) hu).mpr
  exact ⟨by simp, D, contDiffOn_zero.mpr hDc,hd⟩

lemma derivWithin_slab_assemble {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} {a : W} {A : U →L[ℝ] W} {t T : ℝ} {x : U}
    (hT : 0<T) (ht : t∈Icc 0 T)
    (hd : HasFDerivWithinAt F (assembleDerivative a A) {p | p.1∈Icc 0 T} (t,x)) :
    derivWithin (fun r => F (r,x)) (Icc 0 T) t=a := by
  have hh := hd.comp_hasDerivWithinAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt (s:=Icc 0 T))
    (fun r hr => hr)
  have he : assembleDerivative a A (1,0)=a := by simp [assembleDerivative]
  simpa only [Function.comp_def,id_eq,he] using hh.derivWithin (uniqueDiffOn_Icc hT t ht)

lemma weighted_uniform_sum {ι : Type} [Fintype ι] {X W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set X}
    {F : ι → ℕ → X → W} {g : ι → X → W} (w : ι → ℝ)
    (h : ∀ b, TendstoUniformlyOn (F b) (g b) atTop s) :
    TendstoUniformlyOn (fun n x => ∑ b, w b • F b n x) (fun x => ∑ b, w b • g b x) atTop s := by
  classical
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty => rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; exact .of_forall fun n x hx => by simpa using hε
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (((w i • ContinuousLinearMap.id ℝ W).uniformContinuous.comp_tendstoUniformlyOn (h i)).add ih)
end Limits
end
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter Metric MeasureTheory
open scoped ContDiff Topology
noncomputable section
private lemma ampLimit {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {T : ℝ} {g : ℕ → ℝ × V → W} {h : ℝ × V → W}
    (conv : TendstoUniformlyOn g h atTop {p | p.1∈Icc 0 T})
    (jet : ∃ C : ℝ, ∀ n, ∀ t∈Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 0 (fun y => g n (t,y)) x‖≤C) :
    ∃ C : ℝ, (∀ n t, t∈Icc 0 T → ∀ x, ‖g n (t,x)‖≤C) ∧ ∀ t, t∈Icc 0 T → ∀ x, ‖h (t,x)‖≤C := by
  obtain ⟨C,hC⟩ := jet
  have hn n t (ht : t∈Icc 0 T) x : ‖g n (t,x)‖≤C := by simpa only [norm_iteratedFDeriv_zero] using hC n t ht x
  exact ⟨C,hn,fun t ht x => le_of_tendsto ((conv.tendsto_at (x:=(t,x)) ht).norm) (.of_forall fun n => hn n t ht x)⟩
private lemma sliceLimit {T : ℝ} {g : ℕ → Field} {h : Field}
    (sm : ∀ n, ContDiff ℝ ∞ (g n)) (conv : TendstoUniformlyOn g h atTop {p | p.1∈Icc 0 T})
    (jet : ∃ C : ℝ, ∀ n, ∀ t∈Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => g n (t,y)) x‖≤C) :
    ∃ D : ℝ × Vec → (Vec →L[ℝ] Vec), TendstoUniformlyOn (fun n p => fderiv ℝ (fun y=>g n (p.1,y)) p.2) D atTop {p | p.1∈Icc 0 T} ∧ ∀ t∈Icc 0 T, ∀ x,HasFDerivAt (fun y => h (t,y)) (D (t,x)) x := by
  obtain ⟨C,c⟩ := jet
  apply Limits.uniform_spatial_derivative_limit (by positivity : 0≤2 * max 0 C) _ _ conv
  · intro n t _; exact ((sm n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  · intro n t ht; apply Limits.curvature_of_second_derivative_bound ((sm n).comp (contDiff_const.prodMk contDiff_id)) (le_max_left _ _)
    exact fun x => (c n t ht x).trans (le_max_right _ _)
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ι _ P v T hT I A u s hf he hb K hm
  obtain ⟨K,hK,cap⟩ := K
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Phase)
  have supp n i t (ht : t∈I) x p (hn : (u n).f i (t,x,p) ≠ 0) : ‖x‖≤R ∧ ‖p‖≤R := by
    have hh := hR (cap n i t ht (subset_tsupport _ hn))
    exact max_le_iff.mp (mem_closedBall_zero_iff.mp hh)
  have mom i : TendstoUniformlyOn (fun n (p : ℝ × Vec) => Limits.rho (fun z => (u n).f i (p.1,z)) p.2)
      (fun p => Limits.rho (fun z => s.f i (p.1,z)) p.2) atTop {p | p.1∈I} ∧
    TendstoUniformlyOn (fun n (p : ℝ × Vec) => Limits.current (fun z => (u n).f i (p.1,z)) p.2)
      (fun p => Limits.current (fun z => s.f i (p.1,z)) p.2) atTop {p | p.1∈I} := by
    obtain ⟨C,hn,hs⟩ := ampLimit (hf i).2.1 ((hf i).2.2 0)
    apply Limits.uniform_source_moments (fun n => ((hf i).1 n).continuous.continuousOn) ((hf i).2.1.continuousOn (.of_forall fun n => ((hf i).1 n).continuous.continuousOn)) (A:=C) (R:=R) (P:=R) _ _ (hf i).2.1
    · exact fun n t ht x p => ⟨hn n t ht (x,p),supp n i t ht x p⟩
    · intro t ht x p; refine ⟨hs t ht (x,p),?_⟩; intro hn
      by_contra h; apply hn; apply tendsto_nhds_unique ((hf i).2.1.tendsto_at (x:=(t,x,p)) ht)
      apply tendsto_const_nhds.congr; intro n; exact (not_ne_iff.mp (fun ne => h (supp n i t ht x p ne))).symm
  let wt := fun i => P.charge i / P.ε₀
  have dr := Limits.weighted_uniform_sum wt (fun i => (mom i).1)
  have dj := Limits.weighted_uniform_sum wt (fun i => (mom i).2)
  obtain ⟨XE,de,hdE⟩ := sliceLimit he.1 he.2.1 (he.2.2 2)
  obtain ⟨XB,db,hdB⟩ := sliceLimit hb.1 hb.2.1 (hb.2.2 2)
  have se n t : Differentiable ℝ (fun y => (u n).E (t,y)) := ((he.1 n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have sb n t : Differentiable ℝ (fun y => (u n).B (t,y)) := ((hb.1 n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have fullE := Limits.uniform_assembleDerivative ((Limits.curlMap.uniformContinuous.comp_tendstoUniformlyOn db).sub dj) de
  have fullB := Limits.uniform_assembleDerivative ((Limits.curlMap.uniformContinuous.comp_tendstoUniformlyOn de).neg) db
  obtain ⟨ec,ed⟩ := Limits.c1_slab_uniform_derivative hT he.1 he.2.1 (fullE.congr (.of_forall fun n p hp => by
    change Limits.assembleDerivative _ _ = fderiv ℝ (u n).E p
    rw [Limits.fderiv_eq_assemble ((he.1 n).differentiable (by simp))]; congr 1
    have eq := (hm n p.1 hp p.2).1
    change _ = Limits.curl _ _ - _ at eq
    rw [Limits.curl_eq_curlMap (sb n p.1)] at eq; exact eq.symm))
  obtain ⟨bc,bd⟩ := Limits.c1_slab_uniform_derivative hT hb.1 hb.2.1 (fullB.congr (.of_forall fun n p hp => by
    change Limits.assembleDerivative _ _ = fderiv ℝ (u n).B p
    rw [Limits.fderiv_eq_assemble ((hb.1 n).differentiable (by simp))]; congr 1
    have eq := (hm n p.1 hp p.2).2.1
    change _ = -Limits.curl _ _ at eq
    rw [Limits.curl_eq_curlMap (se n p.1)] at eq; exact eq.symm))
  refine ⟨ec,bc,?_⟩; intro t ht
  have sle : Differentiable ℝ (fun y => s.E (t,y)) := fun x => (hdE t ht x).differentiableAt
  have slb : Differentiable ℝ (fun y => s.B (t,y)) := fun x => (hdB t ht x).differentiableAt
  refine ⟨?_,?_,?_,?_⟩ <;> intro x
  · change _ - Limits.curl _ _ = _
    rw [Limits.derivWithin_slab_assemble hT ht (ed (t,x) ht),Limits.curl_eq_curlMap slb,(hdB t ht x).fderiv]; dsimp only [Pi.sub_apply,Function.comp_apply,Limits.current,wt]; rw [sub_sub_cancel_left]; rfl
  · change _ + Limits.curl _ _ = _
    rw [Limits.derivWithin_slab_assemble hT ht (bd (t,x) ht),Limits.curl_eq_curlMap sle,(hdE t ht x).fderiv]; exact neg_add_cancel _
  · change Limits.divergence _ _ = _; rw [Limits.divergence_eq_divMap sle,(hdE t ht x).fderiv]
    apply tendsto_nhds_unique ((Limits.divMap.uniformContinuous.comp_tendstoUniformlyOn de).tendsto_at (x:=(t,x)) ht)
    apply (dr.tendsto_at (x:=(t,x)) ht).congr; intro n
    exact ((Limits.divergence_eq_divMap (se n t) x).symm.trans (hm n t ht x).2.2.1).symm
  · change Limits.divergence _ _ = _; rw [Limits.divergence_eq_divMap slb,(hdB t ht x).fderiv]
    apply tendsto_nhds_unique ((Limits.divMap.uniformContinuous.comp_tendstoUniformlyOn db).tendsto_at (x:=(t,x)) ht)
    apply tendsto_const_nhds.congr; intro n
    exact ((Limits.divergence_eq_divMap (sb n t) x).symm.trans (hm n t ht x).2.2.2).symm
end
end


/-! #### Step R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4 (merged upstream proof; declarations identical to ones above are not repeated) -/
section

noncomputable section
namespace Limits
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Pointwise RealInnerProductSpace
abbrev Field := ℝ × Vec → Vec

def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i

def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

structure Solution where
  f : Particle
  E : Field
  B : Field

lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]

lemma sum_basis (v : Vec) : ∑ i : Fin 3, v i • basis i = v := by
  ext j
  simp [basis, Pi.single_apply]

lemma clm_sum_basis (L : Vec →L[ℝ] ℝ) (v : Vec) :
    L v = ∑ i : Fin 3, v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]

def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))

def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2

lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

lemma fderiv_phase_split {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} {y v u K : Vec} (hg : DifferentiableAt ℝ g (y,v)) :
    fderiv ℝ (fun z => g (z,v)) y u+fderiv ℝ (fun w => g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K) := by
  have hiy : HasFDerivAt (fun z : Vec => (z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0 : Vec →L[ℝ] Vec)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hiv : HasFDerivAt (fun w : Vec => (y,w))
      ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hy := hg.hasFDerivAt.comp y hiy
  have hv := hg.hasFDerivAt.comp v hiv
  have hy' : fderiv ℝ (fun z => g (z,v)) y u=fderiv ℝ g (y,v) (u,0) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L u) hy.fderiv using 1 <;> rfl
  have hv' : fderiv ℝ (fun w => g (y,w)) v K=fderiv ℝ g (y,v) (0,K) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp

lemma cross_sub_right (a b c : Vec) : cross a (b-c) = cross a b-cross a c := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

def GlobalFieldBound (T L : ℝ) (E B : Field) : Prop :=
  ∀ t∈Icc 0 T, ∀ x : Vec, ‖E (t,x)‖≤L ∧ ‖B (t,x)‖≤L

def PhaseParticleLip (T M : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, ∀ z z' : Phase, |f (t,z)-f (t,z')|≤M*‖z-z'‖

def PhaseParticleCurvature (T H : ℝ) (f : Particle) : Prop :=
  ∀ t∈Icc 0 T, CurvatureBound (fun z => f (t,z)) H

lemma uniform_clm_apply_bounded {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : ℕ → X → (U →L[ℝ] W)} {U' : ℕ → X → U}
    {a : X → (U →L[ℝ] W)} {u : X → U} {S : Set X} {M N : ℝ}
    (hM : 0≤M) (hN : 0≤N)
    (hA : TendstoUniformlyOn A a atTop S) (hu : TendstoUniformlyOn U' u atTop S)
    (hbA : ∀ n, ∀ x∈S, ‖A n x‖≤M) (hbu : ∀ x∈S, ‖u x‖≤N) :
    TendstoUniformlyOn (fun n x => A n x (U' n x)) (fun x => a x (u x)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := ε/(2*(M+N+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hnA hnu x hx
  rw [dist_comm,dist_eq_norm]
  have h1 := hnA x hx
  have h2 := hnu x hx
  rw [dist_comm,dist_eq_norm] at h1 h2
  have he : A n x (U' n x)-a x (u x)=A n x (U' n x-u x)+(A n x-a x) (u x) := by simp
  rw [he]
  apply (norm_add_le _ _).trans_lt
  have hb1 : ‖A n x (U' n x-u x)‖≤M*δ := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hbA n x hx) h2.le (norm_nonneg _) hM)
  have hb2 : ‖(A n x-a x) (u x)‖≤δ*N := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul h1.le (hbu x hx) (norm_nonneg _) hδ.le)
  have hd : δ*(2*(M+N+1))=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma lorentzField_same_point_bound (E B E' B' : Field) (p : ℝ × Phase) :
    ‖lorentzField E B p-lorentzField E' B' p‖≤
      ‖E (p.1,p.2.1)-E' (p.1,p.2.1)‖+‖B (p.1,p.2.1)-B' (p.1,p.2.1)‖ := by
  have he : E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))-
      (E' (p.1,p.2.1)+cross (velocity p.2.2) (B' (p.1,p.2.1)))=
      E (p.1,p.2.1)-E' (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1)-B' (p.1,p.2.1)) := by
    rw [cross_sub_right]; abel
  have hb := (norm_cross_le (velocity p.2.2) (B (p.1,p.2.1)-B' (p.1,p.2.1))).trans
    (mul_le_mul_of_nonneg_right (norm_velocity_lt_one p.2.2).le (norm_nonneg _))
  change max ‖velocity p.2.2-velocity p.2.2‖
    ‖E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))-
      (E' (p.1,p.2.1)+cross (velocity p.2.2) (B' (p.1,p.2.1)))‖≤_
  rw [sub_self,norm_zero,he]
  exact max_le (by positivity) ((norm_add_le _ _).trans (add_le_add le_rfl (by simpa only [one_mul] using hb)))

lemma uniform_lorentzField {E B : ℕ → Field} {e b : Field} {T : ℝ}
    (hE : TendstoUniformlyOn E e atTop {p | p.1∈Icc 0 T})
    (hB : TendstoUniformlyOn B b atTop {p | p.1∈Icc 0 T}) :
    TendstoUniformlyOn (fun n => lorentzField (E n) (B n)) (lorentzField e b) atTop {p | p.1∈Icc 0 T} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hE (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hB (ε/2) (by positivity)] with n hnE hnB p hp
  have he := hnE (p.1,p.2.1) hp
  have hb := hnB (p.1,p.2.1) hp
  rw [dist_comm,dist_eq_norm] at he hb ⊢
  exact (lorentzField_same_point_bound _ _ _ _ p).trans_lt (by linarith)

lemma lorentzField_norm_bound {E B : Field} {T L : ℝ}
    (hL : 0≤L) (hb : GlobalFieldBound T L E B) (p : ℝ × Phase) (hp : p.1∈Icc 0 T) :
    ‖lorentzField E B p‖≤1+2*L := by
  have hh := hb p.1 hp p.2.1
  have hc := (norm_cross_le (velocity p.2.2) (B (p.1,p.2.1))).trans
    (mul_le_mul (norm_velocity_lt_one p.2.2).le hh.2 (norm_nonneg _) zero_le_one)
  change max ‖velocity p.2.2‖ ‖E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))‖≤_
  exact max_le ((norm_velocity_lt_one p.2.2).le.trans (by linarith))
    ((norm_add_le _ _).trans (by linarith))

lemma particle_derivative_from_transport {S : ℕ → Solution}
    {E B : Field} {f : Particle} {T H M L : ℝ} (hH : 0≤H) (hM : 0≤M) (hL : 0≤L)
    (hr : ∀ n, ContDiff ℝ ∞ (S (n+1)).f)
    (htransport : ∀ n, ∀ t∈Icc 0 T,∀ z, fderiv ℝ (S (n+1)).f (t,z) (1,lorentzField (S n).E (S n).B (t,z))=0)
    (hc : ∀ n, PhaseParticleCurvature T H (S (n+1)).f)
    (hlip : ∀ n, PhaseParticleLip T M (S (n+1)).f)
    (hlb : GlobalFieldBound T L E B)
    (hfl : TendstoUniformlyOn (fun n => (S (n+1)).f) f atTop {p | p.1∈Icc 0 T})
    (hEl : TendstoUniformlyOn (fun n => (S n).E) E atTop {p | p.1∈Icc 0 T})
    (hBl : TendstoUniformlyOn (fun n => (S n).B) B atTop {p | p.1∈Icc 0 T}) :
    ∃ Z : ℝ × Phase → (Phase →L[ℝ] ℝ),
      TendstoUniformlyOn (fun n p => fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2) Z atTop {p | p.1∈Icc 0 T} ∧
      (∀ t∈Icc 0 T, ∀ z, HasFDerivAt (fun w => f (t,w)) (Z (t,z)) z) ∧
      TendstoUniformlyOn (fun n p => fderiv ℝ (S (n+1)).f p)
        (fun p => assembleDerivative (-Z p (lorentzField E B p)) (Z p)) atTop {p | p.1∈Icc 0 T} := by
  have hs (n : ℕ) (t : ℝ) : Differentiable ℝ (fun z => (S (n+1)).f (t,z)) :=
    ((hr n).differentiable (by simp)).comp ((differentiable_const t).prodMk differentiable_id)
  obtain ⟨Z,hZ,hdZ⟩ := uniform_spatial_derivative_limit hH (fun n t ht => hs n t) hc hfl
  have hbZ (n : ℕ) (p : ℝ × Phase) (hp : p.1∈Icc 0 T) :
      ‖fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2‖≤M := by
    apply norm_fderiv_le_of_lip' ℝ hM
    exact Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hlip n p.1 hp z p.2
  have heval := uniform_clm_apply_bounded hM (show 0≤1+2*L by positivity)
    hZ (uniform_lorentzField hEl hBl) hbZ (lorentzField_norm_bound hL hlb)
  have hh := uniform_assembleDerivative heval.neg hZ
  refine ⟨Z,hZ,hdZ,hh.congr (Eventually.of_forall fun n p hp => ?_)⟩
  symm
  change fderiv ℝ (S (n+1)).f p=assembleDerivative
    (-fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2 (lorentzField (S n).E (S n).B p))
    (fderiv ℝ (fun z => (S (n+1)).f (p.1,z)) p.2)
  rw [fderiv_eq_assemble ((hr n).differentiable (by simp))]
  congr 1
  have ht := htransport n p.1 hp p.2
  change fderiv ℝ (S (n+1)).f p (1,lorentzField (S n).E (S n).B p)=0 at ht
  have he : ((1 : ℝ),lorentzField (S n).E (S n).B p)=(1,0)+(0,lorentzField (S n).E (S n).B p) := by simp
  rw [he,map_add] at ht
  rw [fderiv_spatial_slice ((hr n).differentiable (by simp))]
  exact eq_neg_of_add_eq_zero_left ht
end Limits
end
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter Metric MeasureTheory
open scoped ContDiff Topology
noncomputable section
theorem leaf_main_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro ι _ P v T hT I A u s hf he hb tr
  obtain ⟨CE,_,e⟩ := ampLimit he.2.1 (he.2.2 0)
  obtain ⟨CB,_,b⟩ := ampLimit hb.2.1 (hb.2.2 0)
  let L := max 0 (max CE CB)
  have hL : 0≤L := le_max_left _ _
  suffices h : ∀ i, ContDiffOn ℝ 1 (s.f i) (densitySlab T) ∧ ∀ t∈I,∀ x p,
      derivWithin (fun r => s.f i (r,x,p)) I t + (∑ j,v p j * partialDeriv (fun y => s.f i (t,y,p)) x j) +
      (∑ j,((P.charge i/(P.mass i*P.c^2)) • (s.E (t,x)+cross (v p) (s.B (t,x)))) j * partialDeriv (fun w => s.f i (t,x,w)) p j)=0 from
    ⟨fun i => (h i).1,fun t ht i => (h i).2 t ht⟩
  intro i
  let k := P.charge i/(P.mass i*P.c^2)
  let S : ℕ → Limits.Solution := fun n => ⟨(u n).f i,k • (u n).E,k • (u n).B⟩
  obtain ⟨C2,c2⟩ := (hf i).2.2 2
  obtain ⟨C1,c1⟩ := (hf i).2.2 1
  have cur n : Limits.PhaseParticleCurvature T (2 * max 0 C2) (S (n+1)).f := by
    intro t ht
    apply Limits.curvature_of_second_derivative_bound (((hf i).1 (n+1)).comp (contDiff_const.prodMk contDiff_id)) (le_max_left _ _)
    exact fun x => (c2 _ _ ht x).trans (le_max_right _ _)
  have lip n : Limits.PhaseParticleLip T (max 0 C1) (S (n+1)).f := by
    intro t ht z z'
    change ‖(u (n+1)).f i (t,z) - (u (n+1)).f i (t,z')‖≤_
    apply (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (((hf i).1 (n+1)).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y) _ (mem_univ z') (mem_univ z)
    intro y _; rw [← norm_iteratedFDeriv_one]; exact (c1 _ _ ht y).trans (le_max_right _ _)
  have eqn n t (ht : t∈I) z : fderiv ℝ (S (n+1)).f (t,z) (1,Limits.lorentzField (S n).E (S n).B (t,z))=0 := by
    change fderiv ℝ ((u (n+1)).f i) (t,z) (1,Limits.velocity z.2,k • (u n).E (t,z.1)+Limits.cross _ (k • (u n).B (t,z.1)))=0
    rw [Limits.cross_smul_right,← smul_add]; exact tr n i t ht z
  have conv := (hf i).2.1.seq_tendstoUniformlyOn (fun n => n+1) (tendsto_add_atTop_nat 1)
  obtain ⟨Z,_,hz,df⟩ := Limits.particle_derivative_from_transport (S:=S) (by positivity : 0≤2*max 0 C2) (le_max_left 0 C1) (mul_nonneg (abs_nonneg k) hL)
    (fun n => (hf i).1 (n+1)) eqn cur lip (E:=k • s.E) (B:=k • s.B) (by
      intro t ht x; simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs]; exact ⟨mul_le_mul_of_nonneg_left ((e t ht x).trans ((le_max_left CE CB).trans (le_max_right 0 _))) (abs_nonneg _),mul_le_mul_of_nonneg_left ((b t ht x).trans ((le_max_right CE CB).trans (le_max_right 0 _))) (abs_nonneg _)⟩) conv
    ((k • ContinuousLinearMap.id ℝ Vec).uniformContinuous.comp_tendstoUniformlyOn he.2.1)
    ((k • ContinuousLinearMap.id ℝ Vec).uniformContinuous.comp_tendstoUniformlyOn hb.2.1)
  obtain ⟨hc,hd⟩ := Limits.c1_slab_uniform_derivative hT (fun n => (hf i).1 (n+1)) conv df
  refine ⟨hc,?_⟩; intro t ht x p
  rw [Limits.derivWithin_slab_assemble hT ht (hd (t,x,p) ht)]
  simp only [partialDeriv,show basis = Limits.basis from rfl]
  rw [← Limits.clm_sum_basis,← Limits.clm_sum_basis,add_assoc,Limits.fderiv_phase_split (hz t ht (x,p)).differentiableAt,(hz t ht (x,p)).fderiv]
  simp only [Limits.lorentzField,Limits.lorentzPhase,Pi.smul_apply,Limits.cross_smul_right,smul_add]
  exact neg_add_cancel _
end
end


/-! #### Step R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 (merged upstream proof; declarations identical to ones above are not repeated) -/
section

section

namespace OAI

noncomputable section

namespace RVM

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

def CurvatureBound {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : U → W) (C : ℝ) : Prop :=
  ∀ x h, ‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤C*‖h‖^2

lemma taylor_remainder_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) (x y : U) :
    ‖f y-f x-fderiv ℝ f x (y-x)‖≤H*‖y-x‖^2 := by
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (f:=f) (φ:=fderiv ℝ f x) (C:=H*‖y-x‖) (fun z _ => hf z)
    (fun z hz => (hD x z).trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hz) hH))
    (show x∈closedBall x ‖y-x‖ by simp)
    (show y∈closedBall x ‖y-x‖ by simp only [mem_closedBall,dist_eq_norm,le_refl])
  exact h.trans_eq (by ring)

lemma curvature_of_fderiv_lipschitz {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : Differentiable ℝ f) {H : ℝ} (hH : 0≤H)
    (hD : ∀ x y, ‖fderiv ℝ f y-fderiv ℝ f x‖≤H*‖y-x‖) : CurvatureBound f (2*H) := by
  intro x v
  have hp := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x+v)
  have hm := taylor_remainder_of_fderiv_lipschitz hf hH hD x (x-v)
  simp only [add_sub_cancel_left,sub_sub_cancel_left,norm_neg,map_neg] at hp hm
  have he : f (x+v)+f (x-v)-(2:ℝ) • f x =
      (f (x+v)-f x-fderiv ℝ f x v)+(f (x-v)-f x+fderiv ℝ f x v) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add hp (by simpa only [sub_neg_eq_add] using hm))).trans_eq (by ring)









lemma CurvatureBound.add {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x+g x) (H+K) := by
  intro x v
  have he : f (x+v)+g (x+v)+(f (x-v)+g (x-v))-(2:ℝ) • (f x+g x)=
      (f (x+v)+f (x-v)-(2:ℝ) • f x)+(g (x+v)+g (x-v)-(2:ℝ) • g x) := by module
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add (hf x v) (hg x v))).trans_eq (by ring)













lemma CurvatureBound.neg {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hf : CurvatureBound f H) : CurvatureBound (fun x => -f x) H := by
  intro x v
  simpa only [← neg_add,smul_neg,neg_sub_neg,norm_sub_rev] using hf x v

lemma CurvatureBound.sub {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H K : ℝ} (hf : CurvatureBound f H) (hg : CurvatureBound g K) :
    CurvatureBound (fun x => f x-g x) (H+K) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg







lemma curvature_of_second_derivative_bound {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} (hf : ContDiff ℝ ∞ f) {H : ℝ} (hH : 0≤H)
    (hb : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖≤H) : CurvatureBound f (2*H) := by
  apply curvature_of_fderiv_lipschitz (hf.differentiable (by simp)) hH
  intro x y
  apply (convex_univ : Convex ℝ (univ : Set U)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hf.fderiv_right (by decide : (1:ℕ∞ω)+1≤∞)).differentiable (by norm_num) z) _ (mem_univ _) (mem_univ _)
  intro z _
  simpa only [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using hb z
















end

section

open Set Filter MeasureTheory
open scoped Topology



universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]



end


open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section







universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]




end






open Set Filter Metric MeasureTheory
open scoped Topology ContDiff



end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

lemma CurvatureBound.taylor {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (x v : U) :
    ‖f (x+v)-f x-fderiv ℝ f x v‖≤H*‖v‖^2 := by
  let q : ℕ → W := fun n => (2:ℝ)^n • (f (x+(1/2:ℝ)^n • v)-f x)
  have hD : HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
    have hd := (hf (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const v))
    simpa only [zero_smul,add_zero,one_smul,zero_add,Function.comp_def,Pi.add_apply,id_eq] using hd
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall (fun n => by simp only [mem_Ioi]; positivity)⟩
  have hq : Tendsto q atTop (𝓝 (fderiv ℝ f x v)) := by
    simpa [Function.comp_def,q,← inv_pow] using hD.tendsto_slope_zero_right.comp hp
  have hb (n : ℕ) : dist (q n) (q (n+1))≤(H*‖v‖^2/2)*(1/2:ℝ)^n := by
    let r : ℝ := (1/2:ℝ)^n
    have hr : 0≤r := by dsimp [r]; positivity
    have hn : 0≤(2:ℝ)^n := by positivity
    have hinv : (2:ℝ)^n*r=1 := by dsimp [r]; rw [← mul_pow]; norm_num
    have hcent := hc (x+(r/2) • v) ((r/2) • v)
    rw [show (x+(r/2) • v)+(r/2) • v=x+r • v by module,
      show (x+(r/2) • v)-(r/2) • v=x by module,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0≤r/2)] at hcent
    have he : q n-q (n+1)=(2:ℝ)^n • (f (x+r • v)+f x-(2:ℝ) • f (x+(r/2) • v)) := by
      dsimp only [q]
      rw [pow_succ,pow_succ]
      change (2:ℝ)^n • (f (x+r • v)-f x)-((2:ℝ)^n*2) • (f (x+(r*(1/2)) • v)-f x)=_
      rw [show r*(1/2)=r/2 by ring]
      module
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
    apply (mul_le_mul_of_nonneg_left hcent hn).trans
    have heq : (2:ℝ)^n*(H*(r/2*‖v‖)^2)=(H*‖v‖^2/4)*r := by
      calc
        _ = (H*‖v‖^2/4)*((2:ℝ)^n*r)*r := by ring
        _ = _ := by rw [hinv]; ring
    rw [heq]
    change (H*‖v‖^2/4)*r≤(H*‖v‖^2/2)*r
    gcongr
    nlinarith [mul_nonneg hH (sq_nonneg ‖v‖)]
  have hh := dist_le_of_le_geometric_of_tendsto₀ (r:=(1/2:ℝ)) (C:=H*‖v‖^2/2) (by norm_num) hb hq
  simpa only [q,pow_zero,one_smul,dist_eq_norm,show (H*‖v‖^2/2)/(1-(1/2:ℝ))=H*‖v‖^2 by ring] using hh

lemma fderiv_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → W} {H ε δ : ℝ} (hc : CurvatureBound f H) (hH : 0≤H)
    (hf : Differentiable ℝ f) (hb : ∀ x, ‖f x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x‖≤2*ε/δ+H*δ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hv' : ‖v‖≤1 := hv.le
  have ht := hc.taylor hH hf x (δ • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ,map_smul] at ht
  have hb' : ‖f (x+δ • v)-f x‖≤2*ε := (norm_sub_le _ _).trans (by linarith [hb (x+δ • v),hb x])
  have hD : δ*‖fderiv ℝ f x v‖≤2*ε+H*δ^2 := by
    have hh := norm_sub_le (f (x+δ • v)-f x) (f (x+δ • v)-f x-δ • fderiv ℝ f x v)
    rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at hh
    have hv2 : ‖v‖^2≤1 := by nlinarith [norm_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_left hv2 (show 0≤H*δ^2 by positivity)]
  have hD' : ‖fderiv ℝ f x v‖≤2*ε/δ+H*δ := by
    have hD' : ‖fderiv ℝ f x v‖≤(2*ε+H*δ^2)/δ :=
      (le_div_iff₀ hδ).mpr (by nlinarith [hD])
    convert hD' using 1
    field_simp
  simpa only [div_one] using hD'

lemma fderiv_difference_bound_of_curvature {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : U → W} {H ε δ : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hfc : CurvatureBound f H) (hgc : CurvatureBound g H) (hH : 0≤H)
    (hfg : ∀ x, ‖f x-g x‖≤ε) (hε : 0≤ε) (hδ : 0<δ) (x : U) :
    ‖fderiv ℝ f x-fderiv ℝ g x‖≤2*ε/δ+2*H*δ := by
  have hb := fderiv_bound_of_curvature (hfc.sub hgc) (add_nonneg hH hH) (hf.sub hg) hfg hε hδ x
  change ‖fderiv ℝ (f-g) x‖≤_ at hb
  rwa [fderiv_sub (hf x) (hg x),← two_mul H] at hb

lemma uniform_spatial_derivative_limit {X U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → X × U → W} {f : X × U → W} {S : Set X} {H : ℝ} (hH : 0≤H)
    (hF : ∀ n, ∀ t∈S, Differentiable ℝ (fun x => F n (t,x)))
    (hc : ∀ n, ∀ t∈S, CurvatureBound (fun x => F n (t,x)) H)
    (hlim : TendstoUniformlyOn F f atTop {p | p.1∈S}) :
    ∃ D : X × U → (U →L[ℝ] W),
      TendstoUniformlyOn (fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2) D atTop {p | p.1∈S} ∧
      ∀ t∈S, ∀ x, HasFDerivAt (fun x => f (t,x)) (D (t,x)) x := by
  let DF : ℕ → X × U → (U →L[ℝ] W) := fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2
  have huc : UniformCauchySeqOn DF atTop {p | p.1∈S} := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let δ := ε/(8*(H+1))
    let η := ε*δ/8
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨K,hK⟩ := Metric.uniformCauchySeqOn_iff.mp hlim.uniformCauchySeqOn η hη
    refine ⟨K,?_⟩
    intro m hm n hn p hp
    have hh := fderiv_difference_bound_of_curvature (hF m p.1 hp) (hF n p.1 hp)
      (hc m p.1 hp) (hc n p.1 hp) hH
      (fun x => (show ‖F m (p.1,x)-F n (p.1,x)‖<η by simpa only [dist_eq_norm] using hK m hm n hn (p.1,x) hp).le)
      hη.le hδ p.2
    rw [dist_eq_norm]
    apply hh.trans_lt
    have hd : δ*(8*(H+1))=ε := by dsimp [δ]; exact div_mul_cancel₀ _ (by positivity)
    have he : 2*η/δ=ε/4 := by dsimp [η]; field_simp; ring
    rw [he]
    nlinarith [mul_nonneg hH hδ.le]
  have hpoint (p : X × U) : ∃ a : U →L[ℝ] W, p.1∈S → Tendsto (fun n => DF n p) atTop (𝓝 a) := by
    by_cases hp : p.1∈S
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq hp)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose D hD using hpoint
  have hdlim := huc.tendstoUniformlyOn_of_tendsto (fun p hp => hD p hp)
  refine ⟨D,hdlim,?_⟩
  intro t ht x
  have hds : TendstoUniformly (fun n x => DF n (t,x)) (fun x => D (t,x)) atTop := by
    simpa only [Function.comp_def,preimage_ofPred_eq,ht,ofPred_true,tendstoUniformlyOn_univ] using hdlim.comp (fun x : U => (t,x))
  exact hasFDerivAt_of_tendstoUniformly hds (fun n x => (hF n t ht x).hasFDerivAt)
    (fun x => hlim.tendsto_at (x:=(t,x)) ht) x

end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u v

lemma contDiff_fderiv_slice {A U W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : A × U → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : A × U => fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  have he (p : A × U) : fderiv ℝ (fun x => F (p.1,x)) p.2 =
      (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ A U) := by
    have hin : HasFDerivAt (fun x : U => (p.1,x)) (ContinuousLinearMap.inr ℝ A U) p.2 := by
      convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
    exact ((hF.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
  simp_rw [he]
  exact (hF.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const

lemma smooth_spatial_limit_nat {A U : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (k : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : ℕ → A × U → W} {f : A × U → W} {S : Set A},
      (∀ n, ContDiff ℝ ∞ (F n)) →
      (∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈S → ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => F n (t,y)) x‖≤C) →
      TendstoUniformlyOn F f atTop {p | p.1∈S} →
      (∀ t∈S, ContDiff ℝ k (fun x => f (t,x))) ∧
      ContinuousOn (fun p : A × U => iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2) {p | p.1∈S} ∧
      TendstoUniformlyOn (fun n (p : A × U) => iteratedFDeriv ℝ k (fun x => F n (p.1,x)) p.2)
        (fun p : A × U => iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2) atTop {p | p.1∈S} := by
  induction k with
  | zero =>
    intro W _ _ _ F f S hF hb hl
    have hc : ContinuousOn f {p | p.1∈S} := hl.continuousOn
      (Frequently.of_forall fun n => (hF n).continuous.continuousOn)
    refine ⟨fun t ht => contDiff_zero.mpr (hc.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ht)),?_,?_⟩
    · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryFin0 ℝ U W).symm.continuous.comp_continuousOn hc
    · simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryFin0 ℝ U W).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hl
  | succ k ih =>
    intro W _ _ _ F f S hF hb hl
    obtain ⟨C,hC,hCb⟩ := hb 2
    obtain ⟨D,hD,hd⟩ := uniform_spatial_derivative_limit (by positivity : 0≤2*C)
      (fun n t ht => ((hF n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (fun n t ht => curvature_of_second_derivative_bound
        ((hF n).comp (contDiff_const.prodMk contDiff_id)) hC (hCb n t ht)) hl
    let DF : ℕ → A × U → (U →L[ℝ] W) := fun n p => fderiv ℝ (fun x => F n (p.1,x)) p.2
    let df : A × U → (U →L[ℝ] W) := fun p => fderiv ℝ (fun x => f (p.1,x)) p.2
    have hdl : TendstoUniformlyOn DF df atTop {p | p.1∈S} :=
      hD.congr_right (fun p hp => (hd p.1 hp p.2).fderiv.symm)
    have hdb : ∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈S → ∀ x,
        ‖iteratedFDeriv ℝ j (fun y => DF n (t,y)) x‖≤C := by
      intro j
      obtain ⟨C,hC,hCb⟩ := hb (j+1)
      exact ⟨C,hC,fun n t ht x => by simpa only [DF,norm_iteratedFDeriv_fderiv] using hCb n t ht x⟩
    obtain ⟨hsc,hjc,hjl⟩ := ih (fun n => contDiff_fderiv_slice (hF n)) hdb hdl
    refine ⟨?_,?_,?_⟩
    · intro t ht
      rw [show (↑(k+1) : ℕ∞ω)=↑k+1 by simp,contDiff_succ_iff_fderiv]
      exact ⟨fun x => (hd t ht x).differentiableAt,by simp,hsc t ht⟩
    · simpa only [df,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryRightEquiv' ℝ k U W).symm.continuous.comp_continuousOn hjc
    · simpa only [DF,df,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using
        (continuousMultilinearCurryRightEquiv' ℝ k U W).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hjl

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section

def SpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2)
      {p | p.1∈Icc (0:ℝ) T}

lemma spatiallySmoothSlab_of_uniform_jets {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {T : ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈Icc (0:ℝ) T → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F n (t,y)) x‖≤C)
    (hl : TendstoUniformlyOn F f atTop {p | p.1∈Icc (0:ℝ) T}) :
    SpatiallySmoothSlab T f := by
  refine ⟨?_,?_⟩
  · intro t ht
    rw [contDiff_infty]
    exact fun n => (smooth_spatial_limit_nat n hF hb hl).1 t ht
  · exact fun n => (smooth_spatial_limit_nat n hF hb hl).2.1


universe u


variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}









end

section
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞} {J : Set ℝ}



end

universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}








end


open Set Filter Metric MeasureTheory
open scoped Topology



section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section
universe u
section Differentiation
variable {H A W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set H} {F : H → A → W} {D : H → A → H →L[ℝ] W}

end Differentiation

variable {H V A : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {S : Set H} (hSc : IsClosed S) (hSv : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)

end

universe u
variable {U V A : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {T : ℝ} (hT : 0<T) (n : ℕ)






end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

universe u
variable {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {J : Set ℝ} {F G : ℝ × U → W}






end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

def BoundedSpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  SpatiallySmoothSlab T F ∧ ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) T, ∀ x,
    ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C

lemma boundedSpatiallySmoothSlab_of_uniform_jets {U W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℕ → ℝ × U → W} {f : ℝ × U → W} {T : ℝ}
    (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hb : ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ n t, t∈Icc (0:ℝ) T → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F n (t,y)) x‖≤C)
    (hl : TendstoUniformlyOn F f atTop {p | p.1∈Icc (0:ℝ) T}) :
    BoundedSpatiallySmoothSlab T f := by
  refine ⟨spatiallySmoothSlab_of_uniform_jets hF hb hl,?_⟩
  intro k
  obtain ⟨C,hC,hCb⟩ := hb k
  refine ⟨C,hC,?_⟩
  intro t ht x
  have hj := (smooth_spatial_limit_nat k hF hb hl).2.2.tendsto_at (x:=(t,x)) ht
  exact le_of_tendsto hj.norm (Eventually.of_forall fun n => hCb n t ht x)











end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM









end RVM

end

end OAI

end


theorem leaf_main_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro V W _ _ _ _ _ _ T hT I A g h ha
  obtain ⟨sm,lim,b⟩ := ha
  have b' k := (b k).choose_spec
  have hh := OAI.RVM.boundedSpatiallySmoothSlab_of_uniform_jets sm (fun k => ⟨max ((b k).choose) 0, le_max_right _ _, fun n t ht x => (b' k n t ht x).trans (le_max_left _ _)⟩) lim
  exact ⟨hh.1.1,hh.1.2, fun k => ⟨(hh.2 k).choose,(hh.2 k).choose_spec.2⟩⟩
end

end OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3


/-! ### Step R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

section
section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI

/-! The multispecies relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVMS

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

structure Species (ι : Type) [Fintype ι] where
  kappa : ι → ℝ
  weight : ι → ℝ
  kappa_ne : ∀ a, kappa a ≠ 0
  weight_ne : ∀ a, weight a ≠ 0
  ratio_pos : ∀ a, 0 < weight a / kappa a

variable {ι : Type} [Fintype ι]

def rho (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : ℝ :=
  ∑ a, σ.weight a * ∫ v : Vec, g a (x, v)
def current (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : Vec :=
  ∑ a, σ.weight a • ∫ v : Vec, g a (x, v) • velocity v




structure Solution (ι : Type) where
  f : ι → Particle
  E : Field
  B : Field

def particleSlab (T : ℝ) : Set (ℝ × Phase) := {z | z.1 ∈ Icc 0 T}
def fieldSlab (T : ℝ) : Set (ℝ × Vec) := {z | z.1 ∈ Icc 0 T}







end RVMS
end

end OAI

end

section

namespace OAI

/-! The one-species relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)
def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v




structure Solution where
  f : Particle
  E : Field
  B : Field








end RVM
end

end OAI

end

section

namespace OAI

/-! Elementary relativistic geometry needed by the retarded-force identity. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

lemma q_pos (v : Vec) : 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)











lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]




































open scoped Topology

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology









lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id





lemma sum_basis (v : Vec) : ∑ i : Fin 3, v i • basis i = v := by
  ext j
  simp [basis, Pi.single_apply]

lemma clm_sum_basis (L : Vec →L[ℝ] ℝ) (v : Vec) :
    L v = ∑ i : Fin 3, v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum, map_smul, smul_eq_mul]








lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]












end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open Set MeasureTheory
open scoped ContDiff

namespace RVM



def lorentzPhase (E B : Vec → Vec) (z : Phase) : Phase :=
  (velocity z.2, E z.1 + cross (velocity z.2) (B z.1))



end RVM

open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal

namespace RVM








end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory

namespace RVM





end RVM

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace RVM
section TimeFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]




end TimeFlow

def lorentzField (E B : Field) (z : ℝ × Phase) : Phase :=
  lorentzPhase (fun x => E (z.1,x)) (fun x => B (z.1,x)) z.2




end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff

section WithinFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]






omit [NormedSpace ℝ E] in



variable [FiniteDimensional ℝ E]







end WithinFlow


lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring





open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open scoped Topology NNReal ContDiff

section SlabUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end SlabUniqueness





open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]




omit [FiniteDimensional ℝ E] in




end

open Set MeasureTheory Filter
open scoped Topology ContDiff









open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff


section HaarFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end HaarFlow






open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal








open Set MeasureTheory Filter
open scoped Topology ContDiff







end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open Set





open Set Filter Metric MeasureTheory
open scoped Topology ContDiff






















lemma fderiv_phase_split {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} {y v u K : Vec} (hg : DifferentiableAt ℝ g (y,v)) :
    fderiv ℝ (fun z => g (z,v)) y u+fderiv ℝ (fun w => g (y,w)) v K =
      fderiv ℝ g (y,v) (u,K) := by
  have hiy : HasFDerivAt (fun z : Vec => (z,v))
      ((ContinuousLinearMap.id ℝ Vec).prod (0 : Vec →L[ℝ] Vec)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const v y)
  have hiv : HasFDerivAt (fun w : Vec => (y,w))
      ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec)) v :=
    (hasFDerivAt_const y v).prodMk (hasFDerivAt_id v)
  have hy := hg.hasFDerivAt.comp y hiy
  have hv := hg.hasFDerivAt.comp v hiv
  have hy' : fderiv ℝ (fun z => g (z,v)) y u=fderiv ℝ g (y,v) (u,0) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L u) hy.fderiv using 1 <;> rfl
  have hv' : fderiv ℝ (fun w => g (y,w)) v K=fderiv ℝ g (y,v) (0,K) := by
    convert congrArg (fun L : Vec →L[ℝ] H => L K) hv.fderiv using 1 <;> rfl
  rw [hy',hv']
  rw [← map_add]
  congr 1
  ext <;> simp




































section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff










































end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff









end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM


def crossCLM (n : Vec) : Vec →L[ℝ] Vec :=
  LinearMap.mkContinuous
    { toFun := cross n
      map_add' := by intro a b; ext i; fin_cases i <;> simp [cross] <;> ring
      map_smul' := by intro a b; exact cross_smul_right n b a }
    ‖n‖ (fun v => norm_cross_le n v)











end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u v

section SpatialDerivatives
variable {A E W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma contDiff_iteratedFDeriv_slice {F : A × E → W} (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : A × E => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp hF
  | succ n ih =>
    let G : A × E → (E [×n]→L[ℝ] W) := fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
    change ContDiff ℝ ∞ G at ih
    have he (p : A × E) : fderiv ℝ (fun x => G (p.1,x)) p.2 =
        (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ A E) := by
      have hin : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ A E) p.2 := by
        convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp p.2 hin).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    change ContDiff ℝ ∞ (fun p : A × E =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm (fderiv ℝ (fun x => G (p.1,x)) p.2))
    simp_rw [he]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm.contDiff.comp
      ((ih.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const)

end SpatialDerivatives

section CompactFamily
variable {α : Type v} {E : Type u} [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

def SmoothCompactFamily (F : α → E → W) : Prop :=
  (∀ a, ContDiff ℝ ∞ (F a)) ∧ ∀ n : ℕ,
    Continuous (fun p : E × α => iteratedFDeriv ℝ n (F p.2) p.1)

lemma SmoothCompactFamily.ofJoint {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A × E → W} (hG : ContDiff ℝ ∞ G) {ι : α → A} (hι : Continuous ι) :
    SmoothCompactFamily (fun a x => G (ι a,x)) := by
  refine ⟨fun a => hG.comp (contDiff_const.prodMk contDiff_id),fun n => ?_⟩
  exact (contDiff_iteratedFDeriv_slice hG n).continuous.comp
    ((hι.comp continuous_snd).prodMk continuous_fst)

lemma SmoothCompactFamily.continuous {F : α → E → W} (hF : SmoothCompactFamily F) :
    Continuous (fun p : E × α => F p.2 p.1) := by
  have h := (continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h

lemma SmoothCompactFamily.derivFamily {F : α → E → W} (hF : SmoothCompactFamily F) :
    SmoothCompactFamily (fun a => fderiv ℝ (F a)) := by
  refine ⟨fun a => (hF.1 a).fderiv_right (m:=∞) (by simp),fun n => ?_⟩
  have he (p : E × α) : iteratedFDeriv ℝ n (fderiv ℝ (F p.2)) p.1 =
      continuousMultilinearCurryRightEquiv' ℝ n E W (iteratedFDeriv ℝ (n+1) (F p.2) p.1) := by
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  simp_rw [he]
  exact (continuousMultilinearCurryRightEquiv' ℝ n E W).continuous.comp (hF.2 (n+1))

variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]

omit [CompleteSpace W] in
lemma hasFDerivAt_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) (x : E) :
    HasFDerivAt (fun y => ∫ a, F a y ∂μ) (∫ a, fderiv ℝ (F a) x ∂μ) x := by
  have hD := hF.derivFamily.continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).image hD |>.isBounded |>.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s:=closedBall x 1) (bound:=fun _ => C) (F':=fun y a => fderiv ℝ (F a) y)
    (closedBall_mem_nhds x (by norm_num))
  · exact Eventually.of_forall (fun y => (hF.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ae_of_all _ (fun a y hy => hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩)
  · exact integrable_const _
  · exact ae_of_all _ (fun a y _ => ((hF.1 a).differentiable (by simp) y).hasFDerivAt)

lemma contDiff_integral_smoothFamily_nat (μ : Measure α) [IsFiniteMeasure μ] (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : α → E → W}, SmoothCompactFamily F → ContDiff ℝ n (fun x => ∫ a, F a x ∂μ) := by
  induction n with
  | zero =>
    intro W _ _ _ F hF
    apply contDiff_zero.mpr
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ hF.continuous.continuousOn
    intro x a _ ha
    exact (ha (mem_univ a)).elim
  | succ n ih =>
    intro W _ _ _ F hF
    rw [show (↑(n+1) : ℕ∞ω) = ↑n+1 by simp,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_integral_smoothFamily μ hF x).differentiableAt,by simp,?_⟩
    have he : fderiv ℝ (fun x => ∫ a, F a x ∂μ) = (fun x => ∫ a, fderiv ℝ (F a) x ∂μ) := by
      funext x
      exact (hasFDerivAt_integral_smoothFamily μ hF x).fderiv
    rw [he]
    exact ih hF.derivFamily

lemma contDiff_integral_smoothFamily (μ : Measure α) [IsFiniteMeasure μ]
    {F : α → E → W} (hF : SmoothCompactFamily F) : ContDiff ℝ ∞ (fun x => ∫ a, F a x ∂μ) := by
  rw [contDiff_infty]
  exact fun n => contDiff_integral_smoothFamily_nat μ n hF


end CompactFamily

variable {E W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]




end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM















def curlMap : (Vec →L[ℝ] Vec) →L[ℝ] Vec :=
  ({ toFun := fun A => WithLp.toLp 2 ![A (basis 1) 2-A (basis 2) 1,
        A (basis 2) 0-A (basis 0) 2,A (basis 0) 1-A (basis 1) 0]
     map_add' := by intro A B; ext i; fin_cases i <;> simp <;> ring
     map_smul' := by intro r A; ext i; fin_cases i <;> simp <;> ring } :
       (Vec →L[ℝ] Vec) →ₗ[ℝ] Vec).toContinuousLinearMap

lemma curl_eq_curlMap {g : Vec → Vec} (hg : Differentiable ℝ g) (x : Vec) :
    curl g x=curlMap (fderiv ℝ g x) := by
  have hi (i j : Fin 3) : spatialPartial (fun y => g y i) x j=(fderiv ℝ g x (basis j)) i := by
    have hh := (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hg x).hasFDerivAt
    change HasFDerivAt (fun y => g y i) _ x at hh
    rw [spatialPartial,hh.fderiv]
    rfl
  ext i
  fin_cases i <;> simp [curl,curlMap,hi]




def assembleDerivative {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Dt : W) (Dx : U →L[ℝ] W) : (ℝ × U) →L[ℝ] W :=
  (ContinuousLinearMap.fst ℝ ℝ U).smulRight Dt+Dx.comp (ContinuousLinearMap.snd ℝ ℝ U)




end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM



end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section

def SpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ k : ℕ, ContinuousOn (fun p : ℝ × U => iteratedFDeriv ℝ k (fun x => F (p.1,x)) p.2)
      {p | p.1∈Icc (0:ℝ) T}



universe u

def SpatialJetRegular {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ∞) (J : Set ℝ) (F : ℝ × U → W) : Prop :=
  (∀ t∈J, ContDiff ℝ ∞ (fun x => F (t,x))) ∧
    ∀ j : ℕ, ContDiffOn ℝ n (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => F (p.1,x)) p.2) {p | p.1∈J}

variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

lemma SpatiallySmoothSlab.spatialJetRegular {F : ℝ × U → W} {T : ℝ}
    (hF : SpatiallySmoothSlab T F) : SpatialJetRegular 0 (Icc 0 T) F :=
  ⟨hF.1,fun j => contDiffOn_zero.mpr (hF.2 j)⟩

lemma SpatialJetRegular.regular {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    ContDiffOn ℝ n F {p | p.1∈J} := by
  have h := (continuousMultilinearCurryFin0 ℝ U W).contDiff.comp_contDiffOn (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply,Prod.mk.eta] using h

lemma SpatialJetRegular.deriv {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    SpatialJetRegular n J (fun p : ℝ × U => fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  refine ⟨fun t ht => (hF.1 t ht).fderiv_right (m:=∞) (by simp),fun j => ?_⟩
  let A : (U [×(j+1)]→L[ℝ] W) →L[ℝ] (U [×j]→L[ℝ] U →L[ℝ] W) :=
    (continuousMultilinearCurryRightEquiv' ℝ j U W).toContinuousLinearEquiv.toContinuousLinearMap
  have he := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=U [×(j+1)]→L[ℝ] W)
    (F:=U [×j]→L[ℝ] U →L[ℝ] W) (n:=(n:ℕ∞ω)) A
  have h := he.comp_contDiffOn (hF.2 (j+1))
  simpa [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def] using h

lemma SpatialJetRegular.clm {F : ℝ × U → V} (hF : SpatialJetRegular n J F) (L : V →L[ℝ] W) :
    SpatialJetRegular n J (fun p => L (F p)) := by
  refine ⟨fun t ht => L.contDiff.comp (hF.1 t ht),fun j => ?_⟩
  let A := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => U) V W) L
  have h := A.contDiff.comp_contDiffOn (hF.2 j)
  apply h.congr
  intro p hp
  exact L.iteratedFDeriv_comp_left (hF.1 p.1 hp).contDiffAt (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))

lemma SpatialJetRegular.add {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (hG : SpatialJetRegular n J G) : SpatialJetRegular n J (fun p => F p+G p) := by
  refine ⟨fun t ht => (hF.1 t ht).add (hG.1 t ht),fun j => ?_⟩
  apply ((hF.2 j).add (hG.2 j)).congr
  intro p hp
  exact congrFun (iteratedFDeriv_add
    ((hF.1 p.1 hp).of_le (show (j:ℕ∞ω)≤∞ by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))) ((hG.1 p.1 hp).of_le (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)))) p.2

lemma SpatialJetRegular.congr {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (he : ∀ p : ℝ × U, p.1∈J → G p=F p) : SpatialJetRegular n J G := by
  have hs (t : ℝ) (ht : t∈J) : (fun x => G (t,x))=(fun x => F (t,x)) := funext fun x => he (t,x) ht
  refine ⟨fun t ht => by rw [hs t ht]; exact hF.1 t ht,fun j => ?_⟩
  apply (hF.2 j).congr
  intro p hp
  rw [hs p.1 hp]

lemma spatialJetRegular_bilinear_jet (j : ℕ) :
    ∀ {V W Z : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (B : V →L[ℝ] W →L[ℝ] Z) {F : ℝ × U → V} {G : ℝ × U → W},
      SpatialJetRegular n J F → SpatialJetRegular n J G →
      ContDiffOn ℝ n (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => B (F (p.1,x)) (G (p.1,x))) p.2)
        {p | p.1∈J} := by
  induction j with
  | zero =>
    intro V W Z _ _ _ _ _ _ B F G hF hG
    have h := ((B.contDiff.comp_contDiffOn hF.regular).clm_apply hG.regular)
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using
      (continuousMultilinearCurryFin0 ℝ U Z).symm.contDiff.comp_contDiffOn h
  | succ j ih =>
    intro V W Z _ _ _ _ _ _ B F G hF hG
    let DF := fun p : ℝ × U => fderiv ℝ (fun x => F (p.1,x)) p.2
    let DG := fun p : ℝ × U => fderiv ℝ (fun x => G (p.1,x)) p.2
    have h1 := ih (B.precompR U) hF hG.deriv
    have h2 := ih (B.precompL U) hF.deriv hG
    have h := (continuousMultilinearCurryRightEquiv' ℝ j U Z).symm.contDiff.comp_contDiffOn (h1.add h2)
    apply h.congr
    intro p hp
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    congr 1
    have he : fderiv ℝ (fun x => B (F (p.1,x)) (G (p.1,x))) =
        fun x => B.precompR U (F (p.1,x)) (DG (p.1,x)) + B.precompL U (DF (p.1,x)) (G (p.1,x)) := by
      funext x
      exact B.fderiv_of_bilinear ((hF.1 p.1 hp).differentiable (by simp) x)
        ((hG.1 p.1 hp).differentiable (by simp) x)
    rw [he]
    have hR : ContDiff ℝ ∞ (fun x => B.precompR U (F (p.1,x)) (DG (p.1,x))) :=
      by
        have hB : ContDiff ℝ ∞ (B.precompR U) := ContinuousLinearMap.contDiff _
        exact (hB.comp (hF.1 p.1 hp)).clm_apply (hG.deriv.1 p.1 hp)
    have hL : ContDiff ℝ ∞ (fun x => B.precompL U (DF (p.1,x)) (G (p.1,x))) :=
      by
        have hB : ContDiff ℝ ∞ (B.precompL U) := ContinuousLinearMap.contDiff _
        exact (hB.comp (hF.deriv.1 p.1 hp)).clm_apply (hG.1 p.1 hp)
    have hj : (j:ℕ∞ω)≤∞ := by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)
    exact congrFun (iteratedFDeriv_add (hR.of_le hj) (hL.of_le hj)) p.2

lemma SpatialJetRegular.bilinear {F : ℝ × U → V} {G : ℝ × U → W}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) (B : V →L[ℝ] W →L[ℝ] Z) :
    SpatialJetRegular n J (fun p => B (F p) (G p)) := by
  exact ⟨fun t ht => (B.contDiff.comp (hF.1 t ht)).clm_apply (hG.1 t ht),
    fun j => spatialJetRegular_bilinear_jet j B hF hG⟩

end

section
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞} {J : Set ℝ}

lemma spatialJetRegular_iterated (j : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × U → W},
      SpatialJetRegular n J F → SpatialJetRegular n J
        (fun p : ℝ × U => iteratedFDeriv ℝ j (fun x => F (p.1,x)) p.2) := by
  induction j with
  | zero =>
    intro W _ _ F hF
    let A : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_zero_eq_comp,Function.comp_def,Prod.mk.eta] using hF.clm A
  | succ j ih =>
    intro W _ _ F hF
    let A : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,Prod.mk.eta] using (ih hF.deriv).clm A

lemma SpatialJetRegular.mono_order {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × U → W} {m : ℕ∞} (hF : SpatialJetRegular n J F) (h : m≤n) : SpatialJetRegular m J F :=
  ⟨hF.1,fun j => (hF.2 j).of_le (by exact_mod_cast h)⟩

end

universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

lemma SpatialJetRegular.precomp {F : ℝ × V → W} (hF : SpatialJetRegular n J F) (L : U →L[ℝ] V) :
    SpatialJetRegular n J (fun p : ℝ × U => F (p.1,L p.2)) := by
  refine ⟨fun t ht => (hF.1 t ht).comp L.contDiff,fun j => ?_⟩
  let A : (V [×j]→L[ℝ] W) →L[ℝ] (U [×j]→L[ℝ] W) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => L)
  have h := A.contDiff.comp_contDiffOn ((hF.2 j).comp
    (contDiffOn_fst.prodMk (L.contDiff.comp_contDiffOn contDiffOn_snd)) (fun p hp => hp))
  apply h.congr
  intro p hp
  exact L.iteratedFDeriv_comp_right (hF.1 p.1 hp) p.2
    (by exact_mod_cast (le_top : (j:ℕ∞)≤⊤))

lemma spatialJetRegular_fixed {F : U → W} (hF : ContDiff ℝ ∞ F) :
    SpatialJetRegular n J (fun p : ℝ × U => F p.2) := by
  refine ⟨fun _ _ => hF,fun j => ?_⟩
  exact ((hF.iteratedFDeriv_right (m:=∞) (i:=j) (by exact_mod_cast (le_top : (⊤:ℕ∞)+(j:ℕ∞)≤⊤))).of_le
    (by exact_mod_cast (le_top : n≤⊤))).comp_contDiffOn contDiffOn_snd

lemma SpatialJetRegular.neg {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    SpatialJetRegular n J (fun p => -F p) := by
  simpa using hF.clm (-(ContinuousLinearMap.id ℝ W))

lemma SpatialJetRegular.sub {F G : ℝ × U → W} (hF : SpatialJetRegular n J F)
    (hG : SpatialJetRegular n J G) : SpatialJetRegular n J (fun p => F p-G p) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

lemma SpatialJetRegular.prodMk {F : ℝ × U → V} {G : ℝ × U → W}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) :
    SpatialJetRegular n J (fun p => (F p,G p)) := by
  convert (hF.clm (ContinuousLinearMap.inl ℝ V W)).add
    (hG.clm (ContinuousLinearMap.inr ℝ V W)) using 1
  simp

lemma SpatialJetRegular.clm_comp_const {F : ℝ × U → (V →L[ℝ] W)}
    (hF : SpatialJetRegular n J F) (L : Z →L[ℝ] V) :
    SpatialJetRegular n J (fun p => (F p).comp L) := by
  exact hF.clm ((ContinuousLinearMap.compL ℝ Z V W).flip L)

lemma SpatialJetRegular.clm_apply {F : ℝ × U → (V →L[ℝ] W)} {G : ℝ × U → V}
    (hF : SpatialJetRegular n J F) (hG : SpatialJetRegular n J G) :
    SpatialJetRegular n J (fun p => F p (G p)) :=
  hF.bilinear hG (ContinuousLinearMap.id ℝ (V →L[ℝ] W))

end


open Set Filter Metric MeasureTheory
open scoped Topology

lemma hasFDerivWithinAt_integral_dominated
    {A H E : Type*} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H → A → E} {F' : A → H →L[ℝ] E} {s : Set H} {x₀ : H} {b : A → ℝ}
    (hF : ∀ᶠ x in 𝓝[s] x₀, Integrable (F x) μ) (hF₀ : Integrable (F x₀) μ)
    (hF' : Integrable F' μ) (hb : Integrable b μ) (hbn : ∀ a, 0 ≤ b a)
    (hlip : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ a ∂μ, ‖F x a-F x₀ a‖ ≤ b a*‖x-x₀‖)
    (hd : ∀ᵐ a ∂μ, HasFDerivWithinAt (F · a) (F' a) s x₀) :
    HasFDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) s x₀ := by
  have hn (x : H) : 0 ≤ ‖x-x₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have he : ∀ᶠ x in 𝓝[s] x₀,
      ‖x-x₀‖⁻¹ * ‖((∫ a, F x a ∂μ)-(∫ a, F x₀ a ∂μ))-(∫ a, F' a ∂μ) (x-x₀)‖ =
      ‖∫ a, ‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀)) ∂μ‖ := by
    filter_upwards [hF] with x hx
    rw [← norm_smul_of_nonneg (hn _), integral_smul, integral_sub,
      integral_sub, ← ContinuousLinearMap.integral_apply hF']
    exacts [hx, hF₀, hx.sub hF₀, hF'.apply_continuousLinearMap _]
  rw [hasFDerivWithinAt_iff_tendsto, tendsto_congr' he,
    ← tendsto_zero_iff_norm_tendsto_zero,
    ← show (∫ a : A, ‖x₀-x₀‖⁻¹ • (F x₀ a-F x₀ a-F' a (x₀-x₀)) ∂μ)=0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun a => b a+‖F' a‖)
  · filter_upwards [hF] with x hx
    exact ((hx.aestronglyMeasurable.sub hF₀.aestronglyMeasurable).sub
      (hF'.aestronglyMeasurable.apply_continuousLinearMap _)).const_smul _
  · filter_upwards [hlip] with x hx
    filter_upwards [hx] with a ha
    calc
      ‖‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀))‖
        ≤ ‖x-x₀‖⁻¹ * (‖F x a-F x₀ a‖+‖F' a (x-x₀)‖) := by
          rw [norm_smul_of_nonneg (hn _)]; gcongr; exact norm_sub_le _ _
      _ ≤ ‖x-x₀‖⁻¹ * (b a*‖x-x₀‖+‖F' a‖*‖x-x₀‖) := by
          gcongr; exact (F' a).le_opNorm _
      _ ≤ b a+‖F' a‖ := by
          rw [← add_mul, ← div_eq_inv_mul]
          have hab := hbn a
          apply div_le_of_le_mul₀ <;> first | rfl | positivity
  · exact hb.add hF'.norm
  · filter_upwards [hd] with a ha
    suffices Tendsto (fun x => ‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀)))
        (𝓝[s] x₀) (𝓝 0) by simpa
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun x => ‖x-x₀‖⁻¹ * ‖F x a-F x₀ a-F' a (x-x₀)‖) =
        (fun x => ‖‖x-x₀‖⁻¹ • (F x a-F x₀ a-F' a (x-x₀))‖) := by
      funext x; rw [norm_smul_of_nonneg (hn x)]
    rwa [hasFDerivWithinAt_iff_tendsto,heq] at ha


section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section
universe u
section Differentiation
variable {H A W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set H} {F : H → A → W} {D : H → A → H →L[ℝ] W}

lemma hasFDerivWithinAt_integral_compactFamily (hSc : IsClosed S) (hSv : Convex ℝ S)
    (hF : ContinuousOn F.uncurry (S ×ˢ univ)) (hD : ContinuousOn D.uncurry (S ×ˢ univ))
    (hd : ∀ x∈S, ∀ a, HasFDerivWithinAt (fun y => F y a) (D x a) S x)
    {x : H} (hx : x∈S) :
    HasFDerivWithinAt (fun y => ∫ a, F y a ∂μ) (∫ a, D x a ∂μ) S x := by
  have hc {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {G : H → A → Z} (hG : ContinuousOn G.uncurry (S ×ˢ univ)) {y : H} (hy : y∈S) :
      Continuous (G y) := by
    apply continuousOn_univ.mp
    exact hG.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun a _ => ⟨hy,mem_univ a⟩)
  have hi (y : H) (hy : y∈S) : Integrable (F y) μ :=
    (hc hF hy).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (D x) μ :=
    (hc hD hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K := S ∩ closedBall x 1
  have hK : IsCompact K := (isCompact_closedBall x 1).inter_left hSc
  obtain ⟨C,hC⟩ := ((hK.prod isCompact_univ).image_of_continuousOn
    (hD.mono (fun p hp => ⟨hp.1.1,hp.2⟩))).isBounded.exists_norm_le
  let B := max C 0
  have hB : 0≤B := le_max_right _ _
  have hb (y : H) (hy : y∈K) (a : A) : ‖D y a‖≤B :=
    (hC _ ⟨(y,a),⟨hy,mem_univ a⟩,rfl⟩).trans (le_max_left _ _)
  have hxl : x∈K := ⟨hx,mem_closedBall_self (by norm_num)⟩
  have hnear : ∀ᶠ y in 𝓝[S] x, y∈K :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (by norm_num)))
  apply hasFDerivWithinAt_integral_dominated
    (hF:=Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[S] x, y∈S) (fun y hy => hi y hy)) (hF₀:=hi x hx)
    (hF':=hiD) (b:=fun _ => B) (hb:=integrable_const _) (hbn:=fun _ => hB)
  · filter_upwards [hnear] with y hy
    exact ae_of_all _ fun a => Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz.1 a).mono inter_subset_left) (fun z hz => hb z hz a)
      (hSv.inter (convex_closedBall x 1)) hxl hy
  · exact ae_of_all _ (hd x hx)
end Differentiation

variable {H V A : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {S : Set H} (hSc : IsClosed S) (hSv : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)

include hv hSc hSv hSu in

lemma contDiffOn_integral_compact_parameter_nat (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : H × V → W}, ContDiffOn ℝ n F (S ×ˢ univ) →
      ContDiffOn ℝ n (fun x => ∫ a, F (x,v a) ∂μ) S := by
  induction n with
  | zero =>
    intro W _ _ _ F hF
    apply contDiffOn_zero.mpr
    apply continuousOn_integral_of_compact_support (k:=univ) isCompact_univ
    · exact hF.continuousOn.comp
        ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
    · intro x a _ ha; exact (ha (mem_univ a)).elim
  | succ n ih =>
    intro W _ _ _ F hF
    have hu := hSu.prod (uniqueDiffOn_univ (𝕜:=ℝ) (E:=V))
    have hn : (↑(n+1) : ℕ∞ω)=(n:ℕ∞ω)+1 := by simp
    rw [hn] at hF ⊢
    let D := fderivWithin ℝ F (S ×ˢ univ)
    have hD : ContDiffOn ℝ n D (S ×ˢ univ) := hF.fderivWithin hu le_rfl
    let L : H →L[ℝ] H × V := ContinuousLinearMap.inl ℝ H V
    have hd (x : H) (hx : x∈S) : HasFDerivWithinAt
        (fun y => ∫ a, F (y,v a) ∂μ) (∫ a, (D (x,v a)).comp L ∂μ) S x := by
      refine hasFDerivWithinAt_integral_compactFamily (μ:=μ)
        (F:=fun y a => F (y,v a)) (D:=fun y a => (D (y,v a)).comp L) hSc hSv ?_ ?_ ?_ hx
      · exact hF.continuousOn.comp
          ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn) (fun p hp => ⟨hp.1,mem_univ _⟩)
      · exact (hD.continuousOn.comp
          ((continuous_fst.prodMk (hv.comp continuous_snd)).continuousOn)
          (fun p hp => ⟨hp.1,mem_univ _⟩)).clm_comp continuousOn_const
      · intro y hy a
        have hi : HasFDerivWithinAt (fun z : H => (z,v a)) L S y := by
          convert ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (v a) y)).hasFDerivWithinAt (s:=S) using 1 <;> rfl
        have ho : HasFDerivWithinAt F (D (y,v a)) (S ×ˢ univ) (y,v a) :=
          (hF.differentiableOn (by simp) (y,v a) ⟨hy,mem_univ _⟩).hasFDerivWithinAt
        exact ho.comp y hi (show MapsTo (fun z : H => (z,v a)) S (S ×ˢ (univ : Set V)) from fun z hz => ⟨hz,mem_univ _⟩)
    rw [contDiffOn_succ_iff_fderivWithin hSu]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt,by simp,?_⟩
    have he (x : H) (hx : x∈S) : fderivWithin ℝ (fun y => ∫ a, F (y,v a) ∂μ) S x =
        ∫ a, (D (x,v a)).comp L ∂μ := (hd x hx).fderivWithin (hSu x hx)
    exact (ih (hD.clm_comp contDiffOn_const)).congr he

end

universe u
variable {U V A : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {T : ℝ} (hT : 0<T) (n : ℕ)

omit [SecondCountableTopology A] in
include hv hT in
lemma contDiffOn_integral_spatialJet
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F) :
    ContDiffOn ℝ n (fun p : ℝ × U => ∫ a, F (p.1,p.2,v a) ∂μ) {p | p.1∈Icc 0 T} := by
  have hs : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
  apply contDiffOn_integral_compact_parameter_nat (μ:=μ)
    (F:=fun p : (ℝ × U) × V => F (p.1.1,p.1.2,p.2)) hv
    (isClosed_Icc.preimage continuous_fst)
    (by simpa only [Set.preimage,hs] using (convex_Icc (𝕜:=ℝ) 0 T).prod (convex_univ (𝕜:=ℝ) (E:=U)))
    (by simpa only [Set.preimage,hs] using (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ (𝕜:=ℝ) (E:=U))) n
  exact hF.regular.comp
    (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd)) (fun p hp => hp.1)

omit [ProperSpace U] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] in
include hv in
lemma spatialJet_compactFamily
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F)
    {t : ℝ} (ht : t∈Icc 0 T) :
    SmoothCompactFamily (fun a x => F (t,x,v a)) := by
  apply SmoothCompactFamily.ofJoint (G:=fun p : V × U => F (t,p.2,p.1))
  · exact (hF.1 t ht).comp (contDiff_snd.prodMk contDiff_fst)
  · exact hv

include hv in
lemma fderiv_integral_spatialJet
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F)
    {t : ℝ} (ht : t∈Icc 0 T) (x : U) :
    fderiv ℝ (fun y => ∫ a, F (t,y,v a) ∂μ) x =
      ∫ a, (fderiv ℝ (fun z => F (t,z)) (x,v a)).comp (ContinuousLinearMap.inl ℝ U V) ∂μ := by
  rw [(hasFDerivAt_integral_smoothFamily μ (spatialJet_compactFamily hv n hF ht) x).fderiv]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  have hi : HasFDerivAt (fun y : U => (y,v a)) (ContinuousLinearMap.inl ℝ U V) x := by
    convert ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (v a) x)) using 1 <;> rfl
  exact (((hF.1 t ht).differentiable (by simp) (x,v a)).hasFDerivAt.comp x hi).fderiv

include hv hT in
lemma spatialJetRegular_integral_jet (j : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F : ℝ × (U × V) → W}, SpatialJetRegular n (Icc 0 T) F →
      ContDiffOn ℝ n (fun p : ℝ × U =>
        iteratedFDeriv ℝ j (fun x => ∫ a, F (p.1,x,v a) ∂μ) p.2) {p | p.1∈Icc 0 T} := by
  induction j with
  | zero =>
    intro W _ _ _ F hF
    let C : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [C,iteratedFDeriv_zero_eq_comp,Function.comp_def] using
      C.contDiff.comp_contDiffOn (contDiffOn_integral_spatialJet hv hT n hF)
  | succ j ih =>
    intro W _ _ _ F hF
    let G := fun p : ℝ × (U × V) =>
      (fderiv ℝ (fun z => F (p.1,z)) p.2).comp (ContinuousLinearMap.inl ℝ U V)
    have hG : SpatialJetRegular n (Icc 0 T) G := hF.deriv.clm_comp_const _
    let C : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hh := C.contDiff.comp_contDiffOn (ih hG)
    apply hh.congr
    intro p hp
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    change _=C _
    have he : fderiv ℝ (fun x => ∫ a, F (p.1,x,v a) ∂μ) =
        (fun x => ∫ a, G (p.1,x,v a) ∂μ) := by
      funext x; exact fderiv_integral_spatialJet hv n hF hp x
    rw [he]
    rfl

include hv hT in
lemma SpatialJetRegular.integral_compact
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F : ℝ × (U × V) → W} (hF : SpatialJetRegular n (Icc 0 T) F) :
    SpatialJetRegular n (Icc 0 T) (fun p : ℝ × U => ∫ a, F (p.1,p.2,v a) ∂μ) := by
  refine ⟨fun t ht => contDiff_integral_smoothFamily μ (spatialJet_compactFamily hv n hF ht),?_⟩
  exact fun j => spatialJetRegular_integral_jet hv hT n j hF

end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

universe u
variable {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {J : Set ℝ} {F G : ℝ × U → W}

omit [ProperSpace U] [CompleteSpace W] in
lemma SpatialJetRegular.compactTimeFamily (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hsub : Icc a b ⊆ J) :
    SmoothCompactFamily (fun t : Icc a b => fun x => F (t,x)) := by
  letI : MeasureSpace (Icc a b) := Measure.Subtype.measureSpace
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨fun t => hF.1 t (hsub t.property),fun j => ?_⟩
  exact (hF.2 j).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    (fun p => hsub p.2.property)

omit [CompleteSpace W] in
lemma SpatialJetRegular.hasFDerivAt_timeIntegral (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hab : a≤b) (hsub : Icc a b ⊆ J) (x : U) :
    HasFDerivAt (fun y => ∫ r in a..b, F (r,y))
      (∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x) x := by
  letI : MeasureSpace (Icc a b) := Measure.Subtype.measureSpace
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure (volume : Measure (Icc a b)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have hh := hasFDerivAt_integral_smoothFamily (volume : Measure (Icc a b))
    (hF.compactTimeFamily hsub) x
  have he (y : U) : (∫ r : Icc a b, F ((r:ℝ),y)) = ∫ r in a..b, F (r,y) := by
    rw [integral_subtype measurableSet_Icc (fun r => F (r,y)),integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have he' : (∫ r : Icc a b, fderiv ℝ (fun y => F ((r:ℝ),y)) x) =
      ∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x := by
    rw [integral_subtype measurableSet_Icc (fun r => fderiv ℝ (fun y => F (r,y)) x),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  simpa only [he,he'] using hh



lemma space_time_derivative_slab {T : ℝ} (hT : 0<T)
    (hF : SpatialJetRegular 0 (Icc 0 T) F) (hG : SpatialJetRegular 0 (Icc 0 T) G)
    (htime : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t)
    {t : ℝ} (ht : t∈Icc 0 T) (x : U) :
    HasDerivWithinAt (fun r => fderiv ℝ (fun y => F (r,y)) x)
      (fderiv ℝ (fun y => G (t,y)) x) (Icc 0 T) t := by
  let DF := fun r => fderiv ℝ (fun y => F (r,y)) x
  let DG := fun r => fderiv ℝ (fun y => G (r,y)) x
  have hcG (y : U) : ContinuousOn (fun r => G (r,y)) (Icc 0 T) :=
    hG.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have hcF (y : U) : ContinuousOn (fun r => F (r,y)) (Icc 0 T) :=
    hF.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have hcDG : ContinuousOn DG (Icc 0 T) :=
    hG.deriv.regular.continuousOn.comp ((continuous_id.prodMk continuous_const).continuousOn) (fun _ hr => hr)
  have he (r : ℝ) (hr : r∈Icc 0 T) : DF r = DF 0+∫ u in 0..r, DG u := by
    have hsub : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hgi (y : U) : IntervalIntegrable (fun u => G (u,y)) volume 0 r :=
      ContinuousOn.intervalIntegrable_of_Icc hr.1 ((hcG y).mono hsub)
    have heq : (fun y => ∫ u in 0..r, G (u,y)) = (fun y => F (r,y)-F (0,y)) := by
      funext y
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ((hcF y).mono hsub) _ (hgi y)
      intro u hu
      exact (htime u ⟨hu.1.le,hu.2.le.trans hr.2⟩ y).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le hr.2))
    have hd := hG.hasFDerivAt_timeIntegral hr.1 hsub x
    rw [heq] at hd
    have hdf := (((hF.1 r hr).differentiable (by simp) x).hasFDerivAt.sub
      (((hF.1 0 ⟨le_rfl,hT.le⟩).differentiable (by simp) x).hasFDerivAt))
    have hh := hd.unique hdf
    change (∫ u in 0..r, DG u)=DF r-DF 0 at hh
    rw [hh]
    abel
  have hgi : IntervalIntegrable DG volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (hcDG.mono (Icc_subset_Icc_right ht.2))
  let : Fact (t∈Icc (0:ℝ) T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T) (t:=Icc 0 T) hgi
    (hcDG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcDG t ht)
  exact (hd.const_add (DF 0)).congr he (he t ht)

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory Asymptotics
open scoped Topology ContDiff Convex

namespace RVM

lemma time_space_isLittleO_sub_sub_fderiv
    {α 𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {u : E} {v w : α → E} {l : Filter α} (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    (s : Set E := Set.univ) (seg : ∀ᶠ χ in l, [w χ -[ℝ] v χ] ⊆ s := by simp)
    {f : α → E → F} {f' : α → E → E →L[𝕜] F}
    (df' : ∀ᶠ p in l ×ˢ 𝓝[s] u, HasFDerivWithinAt (f p.1) (f' p.1 p.2) s p.2)
    {φ : E →L[𝕜] F} (cf' : Tendsto ↿f' (l ×ˢ 𝓝[s] u) (𝓝 φ)) :
    (fun χ => f χ (v χ) - f χ (w χ) - φ (v χ - w χ)) =o[l] (fun χ => v χ - w χ) := by
  rw [isLittleO_iff]
  intro ε hε
  replace df' : ∀ᶠ χ in l, ∀ z ∈ [w χ -[ℝ] v χ], HasFDerivWithinAt (f χ) (f' χ z) s z :=
    df'.segment_of_prod_nhdsWithin hw hv seg
  replace cf' : ∀ᶠ χ in l, ∀ z ∈ [w χ -[ℝ] v χ], ‖f' χ z - φ‖ < ε := by
    simp_rw [Metric.tendsto_nhds, dist_eq_norm_sub] at cf'
    exact (cf' ε hε).segment_of_prod_nhdsWithin hw hv seg
  filter_upwards [seg, df', cf'] with χ seg df' cf'
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (df' z hz).mono seg) (fun z hz => (cf' z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)

lemma hasFDerivWithinAt_of_time_space {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J : Set ℝ} {F : ℝ × U → W} {D : ℝ × U → (U →L[ℝ] W)} {t : ℝ} {x : U} {g : W}
    (ht : t∈J) (hD : ∀ r∈J, ∀ y, HasFDerivAt (fun z => F (r,z)) (D (r,y)) y)
    (hcD : ContinuousOn D {p | p.1∈J})
    (hT : HasDerivWithinAt (fun r => F (r,x)) g J t) :
    HasFDerivWithinAt F (assembleDerivative g (D (t,x))) {p | p.1∈J} (t,x) := by
  let S : Set (ℝ × U) := {p | p.1∈J}
  let l := 𝓝[S] (t,x)
  have hq : Tendsto (fun p : ℝ × U => p) l (𝓝 (t,x)) := nhdsWithin_le_nhds
  have hqt : Tendsto (fun p : ℝ × U => p.1) l (𝓝 t) := continuous_fst.continuousAt.tendsto.comp hq
  have hqx : Tendsto (fun p : ℝ × U => p.2) l (𝓝 x) := continuous_snd.continuousAt.tendsto.comp hq
  have hqtJ : Tendsto (fun p : ℝ × U => p.1) l (𝓝[J] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqt,by exact eventually_mem_nhdsWithin⟩
  have hp : Tendsto (fun q : (ℝ × U) × U => (q.1.1,q.2)) (l ×ˢ 𝓝 x) (𝓝[S] (t,x)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(hqt.comp tendsto_fst).prodMk_nhds tendsto_snd,?_⟩
    exact (eventually_mem_nhdsWithin : ∀ᶠ p in l, p∈S).prod_mk (Eventually.of_forall fun _ => True.intro) |>.mono (fun q h => h.1)
  have heS : (fun q : ℝ × U => F (q.1,q.2)-F (q.1,x)-(D (t,x)) (q.2-x)) =o[l] (fun q => q.2-x) := by
    apply time_space_isLittleO_sub_sub_fderiv (f:=fun q : ℝ × U => fun y => F (q.1,y))
      (f':=fun q : ℝ × U => fun y => D (q.1,y)) hqx tendsto_const_nhds
    · exact ((eventually_mem_nhdsWithin : ∀ᶠ p in l, p∈S).prod_mk (Eventually.of_forall fun _ => True.intro)).mono
        (fun q h => (hD q.1.1 h.1 q.2).hasFDerivWithinAt)
    · exact (hcD (t,x) ht).tendsto.comp (by simpa only [nhdsWithin_univ] using hp)
  have hbS : (fun q : ℝ × U => q.2-x) =O[l] (fun q => q-(t,x)) := by
    apply isBigO_of_le l
    intro q
    exact norm_snd_le (q-(t,x))
  have heT := hT.hasFDerivWithinAt.isLittleO.comp_tendsto hqtJ
  have hbT : (fun q : ℝ × U => q.1-t) =O[l] (fun q => q-(t,x)) := by
    apply isBigO_of_le l
    intro q
    exact norm_fst_le (q-(t,x))
  rw [hasFDerivWithinAt_iff_isLittleO]
  convert (heS.trans_isBigO hbS).add (heT.trans_isBigO hbT) using 1
  ext q
  change F q-F (t,x)-((q.1-t) • g+(D (t,x)) (q.2-x)) =
    (F (q.1,q.2)-F (q.1,x)-(D (t,x)) (q.2-x)) +
      (F (q.1,x)-F (t,x)-(q.1-t) • g)
  abel

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]

lemma iterated_spatial_time_derivative (j : ℕ) {T : ℝ} (hT : 0<T) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      {F G : ℝ × U → W}, SpatialJetRegular 0 (Icc 0 T) F → SpatialJetRegular 0 (Icc 0 T) G →
      (∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t) →
      ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt
        (fun r => iteratedFDeriv ℝ j (fun y => F (r,y)) x)
        (iteratedFDeriv ℝ j (fun y => G (t,y)) x) (Icc 0 T) t := by
  induction j with
  | zero =>
    intro W _ _ _ F G hF hG htime t ht x
    let A : W →L[ℝ] (U [×0]→L[ℝ] W) :=
      (continuousMultilinearCurryFin0 ℝ U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [A,iteratedFDeriv_zero_eq_comp,Function.comp_def] using
      A.hasFDerivAt.comp_hasDerivWithinAt t (htime t ht x)
  | succ j ih =>
    intro W _ _ _ F G hF hG htime t ht x
    have hdtime := fun (t : ℝ) (ht : t ∈ Icc 0 T) (x : U) => space_time_derivative_slab hT hF hG htime ht x
    have hd := ih hF.deriv hG.deriv hdtime t ht x
    let A : (U [×j]→L[ℝ] U →L[ℝ] W) →L[ℝ] (U [×(j+1)]→L[ℝ] W) :=
      (continuousMultilinearCurryRightEquiv' ℝ j U W).symm.toContinuousLinearEquiv.toContinuousLinearMap
    convert! A.hasFDerivAt.comp_hasDerivWithinAt t hd using 1 <;>
      simp only [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv,ContinuousLinearEquiv.coe_coe]

omit [ProperSpace U] in
lemma contDiffOn_assembleDerivative {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω} {S : Set X}
    {G : X → W} {D : X → (U →L[ℝ] W)} (hG : ContDiffOn ℝ n G S) (hD : ContDiffOn ℝ n D S) :
    ContDiffOn ℝ n (fun p => assembleDerivative (G p) (D p)) S := by
  let A : W →L[ℝ] ((ℝ × U) →L[ℝ] W) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × U) W (ContinuousLinearMap.fst ℝ ℝ U)
  exact (A.contDiff.comp_contDiffOn hG).add (hD.clm_comp contDiffOn_const)

lemma spatialJetRegular_succ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {F G : ℝ × U → W} {T : ℝ} (hT : 0<T) (n : ℕ)
    (hF : SpatialJetRegular n (Icc 0 T) F) (hG : SpatialJetRegular n (Icc 0 T) G)
    (htime : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (G (t,x)) (Icc 0 T) t) :
    SpatialJetRegular (n+1) (Icc 0 T) F := by
  have hu : UniqueDiffOn ℝ {p : ℝ × U | p.1∈Icc 0 T} := by
    have he : {p : ℝ × U | p.1∈Icc 0 T}=Icc 0 T ×ˢ (univ : Set U) := by ext p; simp
    rw [he]
    exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨hF.1,fun j => ?_⟩
  let Fj := fun p : ℝ × U => iteratedFDeriv ℝ j (fun y => F (p.1,y)) p.2
  let Gj := fun p : ℝ × U => iteratedFDeriv ℝ j (fun y => G (p.1,y)) p.2
  let Dj := fun p : ℝ × U => fderiv ℝ (fun y => Fj (p.1,y)) p.2
  have hFj : SpatialJetRegular n (Icc 0 T) Fj := spatialJetRegular_iterated j hF
  have hGj : ContDiffOn ℝ n Gj {p | p.1∈Icc 0 T} := hG.2 j
  have hDj : ContDiffOn ℝ n Dj {p | p.1∈Icc 0 T} := hFj.deriv.regular
  have htimej := iterated_spatial_time_derivative j hT
    (hF.mono_order (by simp)) (hG.mono_order (by simp)) htime
  have hd (p : ℝ × U) (hp : p.1∈Icc 0 T) : HasFDerivWithinAt Fj
      (assembleDerivative (Gj p) (Dj p)) {p | p.1∈Icc 0 T} p := by
    apply hasFDerivWithinAt_of_time_space hp _ hDj.continuousOn (htimej p.1 hp p.2)
    intro r hr y
    exact ((hFj.1 r hr).differentiable (by simp) y).hasFDerivAt
  have he (p : ℝ × U) (hp : p.1∈Icc 0 T) :
      fderivWithin ℝ Fj {p | p.1∈Icc 0 T} p=assembleDerivative (Gj p) (Dj p) :=
    (hd p hp).fderivWithin (hu p hp)
  have hn : ((n+1:ℕ∞):ℕ∞ω)=(n:ℕ∞ω)+1 := by simp
  rw [hn,contDiffOn_succ_iff_fderivWithin hu]
  refine ⟨fun p hp => (hd p hp).differentiableWithinAt,by simp,?_⟩
  exact (contDiffOn_assembleDerivative hGj hDj).congr he

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

def crossBilinearCLM : Vec →L[ℝ] Vec →L[ℝ] Vec :=
  ({ toFun := crossCLM
     map_add' := by
       intro a b; ext c i; fin_cases i <;> simp [crossCLM,cross] <;> ring
     map_smul' := by
       intro r a; ext b i; fin_cases i <;> simp [crossCLM,cross] <;> ring } :
    Vec →ₗ[ℝ] Vec →L[ℝ] Vec).toContinuousLinearMap

lemma spatialJetRegular_lorentz {n : ℕ∞} {J : Set ℝ} {E B : Field}
    (hE : SpatialJetRegular n J E) (hB : SpatialJetRegular n J B) :
    SpatialJetRegular n J (lorentzField E B) := by
  have hv : SpatialJetRegular n J (fun p : ℝ × Phase => velocity p.2.2) :=
    spatialJetRegular_fixed (contDiff_velocity.comp contDiff_snd)
  have he := hE.precomp (ContinuousLinearMap.fst ℝ Vec Vec)
  have hb := hB.precomp (ContinuousLinearMap.fst ℝ Vec Vec)
  exact hv.prodMk (he.add (hv.bilinear hb crossBilinearCLM))




lemma compact_particle_velocity_bound {T : ℝ} {s : Solution}
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ t∈Icc 0 T, tsupport (fun z => s.f (t,z)) ⊆ K) :
    ∃ P : ℝ, 0<P ∧ ∀ t∈Icc 0 T, ∀ x v, P<‖v‖ → s.f (t,x,v)=0 := by
  obtain ⟨K,hK,hKf⟩ := hc
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro t ht x v hv
  by_contra hf
  have hb := hC (x,v) (hKf t ht (subset_tsupport _ hf))
  have hn : ‖v‖≤‖(x,v)‖ := by
    change ‖v‖ ≤ max ‖x‖ ‖v‖
    exact le_max_right _ _
  exact (not_lt_of_ge (hn.trans (hb.trans (le_max_left _ _)))) hv

lemma spatialJetRegular_current {T : ℝ} (hT : 0<T) (n : ℕ) {s : Solution}
    (hf : SpatialJetRegular n (Icc 0 T) s.f)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ t∈Icc 0 T, tsupport (fun z => s.f (t,z)) ⊆ K) :
    SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2) := by
  obtain ⟨P,hP,hzero⟩ := compact_particle_velocity_bound hc
  let K := closedBall (0:Vec) P
  letI : MeasureSpace K := Measure.Subtype.measureSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure (volume : Measure K) := ⟨by
    rw [Measure.Subtype.volume_univ isClosed_closedBall.measurableSet.nullMeasurableSet]
    exact (isCompact_closedBall (0:Vec) P).measure_lt_top⟩
  have hv : SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Phase => velocity p.2.2) :=
    spatialJetRegular_fixed (contDiff_velocity.comp contDiff_snd)
  have hG := hf.bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec)
  have hi := hG.integral_compact (μ:=(volume : Measure K)) continuous_subtype_val hT n
  apply hi.congr
  intro p hp
  change current (fun z => s.f (p.1,z)) p.2=∫ a : K, s.f (p.1,p.2,(a:Vec)) • velocity a
  rw [integral_subtype (show MeasurableSet K from isClosed_closedBall.measurableSet)
    (f:=fun v : Vec => s.f (p.1,p.2,v) • velocity v)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hv' : P<‖v‖ := by simpa only [K,mem_closedBall,dist_zero_right,not_le] using hv
  simp only [hzero p.1 hp p.2 v hv',zero_smul]


end RVM
end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]

def SlabEquations (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t ∈ Icc 0 H,
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Icc 0 H) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Icc 0 H) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Icc 0 H) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)





end
end OAI.RVMS

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

lemma differentiableWithinAt_slab_time {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × U → W} {T t : ℝ}
    (hF : ContDiffOn ℝ 1 F {p | p.1∈Icc 0 T}) (ht : t∈Icc 0 T) (x : U) :
    DifferentiableWithinAt ℝ (fun r => F (r,x)) (Icc 0 T) t := by
  exact (hF.differentiableOn (by norm_num) (t,x) ht).comp t
    ((differentiableAt_id.prodMk (differentiableAt_const x)).differentiableWithinAt)
    (fun r hr => hr)







end RVM
end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM











end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} 

/-- Particle right-hand side for species `b`: force `κ_b (E + v × B)`. -/
def msParticleRHS (σ : Species ι) (s : Solution ι) (b : ι) (p : ℝ × Phase) : ℝ :=
  -(fderiv ℝ (fun z => s.f b (p.1,z)) p.2)
    (RVM.lorentzField (fun q => σ.kappa b • s.E q) (fun q => σ.kappa b • s.B q) p)
def msElectricRHS (σ : Species ι) (s : Solution ι) (p : ℝ × Vec) : Vec :=
  RVM.curlMap (fderiv ℝ (fun x => s.B (p.1,x)) p.2) - current σ (fun a z => s.f a (p.1,z)) p.2
def msMagneticRHS (s : Solution ι) (p : ℝ × Vec) : Vec :=
  -RVM.curlMap (fderiv ℝ (fun x => s.E (p.1,x)) p.2)

lemma spatialJetRegular_smul {n : ℕ∞} {J : Set ℝ} {F : ℝ × Vec → Vec} (c : ℝ)
    (hF : RVM.SpatialJetRegular n J F) : RVM.SpatialJetRegular n J (fun p => c • F p) := by
  simpa using hF.clm (c • ContinuousLinearMap.id ℝ Vec)

lemma spatialJetRegular_finsum {n : ℕ∞} {J : Set ℝ} {F : ι → ℝ × Vec → Vec}
    (hF : ∀ b, RVM.SpatialJetRegular n J (F b)) : RVM.SpatialJetRegular n J (fun p => ∑ b, F b p) := by
  classical
  have h : ∀ S : Finset ι, RVM.SpatialJetRegular n J (fun p => ∑ b ∈ S, F b p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (RVM.spatialJetRegular_fixed (n:=n) (J:=J) (contDiff_const (c:=(0:Vec))) : RVM.SpatialJetRegular n J (fun _ : ℝ × Vec => (0:Vec)))
    | insert a S ha ih =>
      simpa only [Finset.sum_insert ha] using (hF a).add ih
  exact h Finset.univ

lemma msParticleRHS_regular {n : ℕ∞} {J : Set ℝ} {s : Solution ι} (b : ι)
    (hf : RVM.SpatialJetRegular n J (s.f b)) (hE : RVM.SpatialJetRegular n J s.E)
    (hB : RVM.SpatialJetRegular n J s.B) :
    RVM.SpatialJetRegular n J (msParticleRHS σ s b) :=
  (hf.deriv.clm_apply (RVM.spatialJetRegular_lorentz (spatialJetRegular_smul _ hE) (spatialJetRegular_smul _ hB))).neg

lemma msMagneticRHS_regular {n : ℕ∞} {J : Set ℝ} {s : Solution ι}
    (hE : RVM.SpatialJetRegular n J s.E) : RVM.SpatialJetRegular n J (msMagneticRHS s) :=
  (hE.deriv.clm RVM.curlMap).neg

lemma msElectricRHS_regular {T : ℝ} (hT : 0<T) (n : ℕ) {s : Solution ι}
    (hf : ∀ b, RVM.SpatialJetRegular n (Icc 0 T) (s.f b)) (hB : RVM.SpatialJetRegular n (Icc 0 T) s.B)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t∈Icc 0 T, tsupport (fun z => s.f b (t,z)) ⊆ K) :
    RVM.SpatialJetRegular n (Icc 0 T) (msElectricRHS σ s) := by
  obtain ⟨K,hK,hk⟩ := hc
  have hj (b : ι) := RVM.spatialJetRegular_current (s:=⟨s.f b,s.E,s.B⟩) hT n (hf b) ⟨K,hK,hk b⟩
  have hs := spatialJetRegular_finsum (fun b => spatialJetRegular_smul (σ.weight b) (hj b))
  exact (hB.deriv.clm RVM.curlMap).sub hs

theorem smooth_of_bounded_c1 {s : Solution ι} {T : ℝ} (hT : 0<T)
    (hfc : ∀ b, ContDiffOn ℝ 1 (s.f b) (particleSlab T)) (hEc : ContDiffOn ℝ 1 s.E (fieldSlab T))
    (hBc : ContDiffOn ℝ 1 s.B (fieldSlab T)) (heq : SlabEquations σ s T)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t∈Icc 0 T, tsupport (fun z => s.f b (t,z)) ⊆ K)
    (hf : ∀ b, RVM.SpatiallySmoothSlab T (s.f b)) (hE : RVM.SpatiallySmoothSlab T s.E)
    (hB : RVM.SpatiallySmoothSlab T s.B) :
    (∀ b, ContDiffOn ℝ ∞ (s.f b) (particleSlab T)) ∧ ContDiffOn ℝ ∞ s.E (fieldSlab T) ∧
      ContDiffOn ℝ ∞ s.B (fieldSlab T) := by
  have hft (b : ι) (t : ℝ) (ht : t∈Icc 0 T) (z : Phase) :
      HasDerivWithinAt (fun r => s.f b (r,z)) (msParticleRHS σ s b (t,z)) (Icc 0 T) t := by
    have he := (heq t ht).1 b z.1 z.2
    have hdiff := ((hf b).1 t ht).differentiable (by simp) z
    simp only [spatialPartial] at he
    simp only [show basis = RVM.basis from rfl] at he
    rw [← RVM.clm_sum_basis,← RVM.clm_sum_basis,add_assoc,RVM.fderiv_phase_split hdiff] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time (hfc b) ht z).hasDerivWithinAt
    have hv : derivWithin (fun r => s.f b (r,z)) (Icc 0 T) t=msParticleRHS σ s b (t,z) := by
      unfold msParticleRHS
      simp only [RVM.lorentzField,RVM.lorentzPhase,RVM.cross_smul_right,← smul_add]
      exact eq_neg_of_add_eq_zero_left he
    rwa [hv] at hderiv
  have hEt (t : ℝ) (ht : t∈Icc 0 T) (x : Vec) :
      HasDerivWithinAt (fun r => s.E (r,x)) (msElectricRHS σ s (t,x)) (Icc 0 T) t := by
    have he := (heq t ht).2.1 x
    change _ - RVM.curl (fun y => s.B (t,y)) x = _ at he
    rw [RVM.curl_eq_curlMap ((hB.1 t ht).differentiable (by simp))] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time hEc ht x).hasDerivWithinAt
    have hv : derivWithin (fun r => s.E (r,x)) (Icc 0 T) t=msElectricRHS σ s (t,x) := by
      unfold msElectricRHS
      rw [sub_eq_iff_eq_add] at he
      rw [he]; abel
    rwa [hv] at hderiv
  have hBt (t : ℝ) (ht : t∈Icc 0 T) (x : Vec) :
      HasDerivWithinAt (fun r => s.B (r,x)) (msMagneticRHS s (t,x)) (Icc 0 T) t := by
    have he := (heq t ht).2.2.1 x
    change _ + RVM.curl (fun y => s.E (t,y)) x = _ at he
    rw [RVM.curl_eq_curlMap ((hE.1 t ht).differentiable (by simp))] at he
    have hderiv := (RVM.differentiableWithinAt_slab_time hBc ht x).hasDerivWithinAt
    have hv : derivWithin (fun r => s.B (r,x)) (Icc 0 T) t=msMagneticRHS s (t,x) :=
      eq_neg_of_add_eq_zero_left he
    rwa [hv] at hderiv
  have hh (n : ℕ) : (∀ b, RVM.SpatialJetRegular n (Icc 0 T) (s.f b)) ∧
      RVM.SpatialJetRegular n (Icc 0 T) s.E ∧ RVM.SpatialJetRegular n (Icc 0 T) s.B := by
    induction n with
    | zero => exact ⟨fun b => (hf b).spatialJetRegular,hE.spatialJetRegular,hB.spatialJetRegular⟩
    | succ n ih =>
      exact ⟨fun b => RVM.spatialJetRegular_succ hT n (ih.1 b) (msParticleRHS_regular b (ih.1 b) ih.2.1 ih.2.2) (hft b),
        RVM.spatialJetRegular_succ hT n ih.2.1 (msElectricRHS_regular hT n ih.1 ih.2.2 hc) hEt,
        RVM.spatialJetRegular_succ hT n ih.2.2 (msMagneticRHS_regular ih.2.1) hBt⟩
  refine ⟨fun b => ?_,?_,?_⟩ <;> rw [contDiffOn_infty]
  · exact fun n => ((hh n).1 b).regular
  · exact fun n => (hh n).2.1.regular
  · exact fun n => (hh n).2.2.regular


end
end OAI.RVMS

end

namespace SlabSource
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def kappa (a : ι) := P.charge a / (P.mass a * P.c^2)
def weight (a : ι) := P.charge a / P.ε₀
theorem ratio (a : ι) : weight P a / kappa P a = P.mass a * P.c^2 / P.ε₀ := by
  unfold weight kappa
  field_simp [P.charge_ne a,P.mass_pos a |>.ne',P.c_pos.ne',P.ε₀_pos.ne']
theorem ratio_pos (a : ι) : 0 < weight P a / kappa P a := by
  rw [ratio]; exact div_pos (mul_pos (P.mass_pos a) (sq_pos_of_pos P.c_pos)) P.ε₀_pos
def species : OAI.RVMS.Species ι := ⟨kappa P,weight P,fun a => div_ne_zero (P.charge_ne a) (mul_ne_zero (P.mass_pos a).ne' (pow_ne_zero _ P.c_pos.ne')),fun a => div_ne_zero (P.charge_ne a) P.ε₀_pos.ne', ratio_pos P⟩

end
end SlabSource
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro ι _ P v T hT s I h
  obtain ⟨hf,hF,hK,heq,hjf,hjF⟩ := h
  let r : OAI.RVMS.Solution ι := ⟨s.f,s.E,s.B⟩
  exact OAI.RVMS.smooth_of_bounded_c1 (σ:=SlabSource.species P) (s:=r) hT hf (hF s.E (by simp)) (hF s.B (by simp)) heq hK hjf (hjF s.E (by simp)) (hjF s.B (by simp))
end


/-! #### Step R1.H1.R1.H1.R1.H1.R1.H3 (merged upstream proof; declarations identical to ones above are not repeated) -/
section

open Set Filter MeasureTheory Metric
noncomputable local instance pasteMS {A : Type*} [MeasureSpace A] {p : A → Prop} : MeasureSpace (Subtype p) := Measure.Subtype.measureSpace
open scoped Topology ContDiff Interval
section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI

/-! The multispecies relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVMS

variable {ι : Type} [Fintype ι]

structure Datum (ι : Type) where
  f₀ : ι → Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec



end RVMS
end

end OAI

end

section

namespace OAI

/-! The one-species relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

end RVM
end

end OAI

end

section

namespace OAI

/-! Elementary relativistic geometry needed by the retarded-force identity. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

open scoped Topology

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology









end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open Set MeasureTheory Metric
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open Set MeasureTheory
open scoped ContDiff

namespace RVM



end RVM

open scoped Topology ContDiff NNReal

namespace RVM








end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Filter
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory

namespace RVM





end RVM


namespace RVM
section TimeFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]







end TimeFlow

end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff

section WithinFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]






omit [NormedSpace ℝ E] in



variable [FiniteDimensional ℝ E]







end WithinFlow


open Set MeasureTheory Filter Metric ODE

section SlabUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end SlabUniqueness





open Set MeasureTheory Filter Metric

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]




omit [FiniteDimensional ℝ E] in




end












section HaarFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end HaarFlow






open Set Filter Metric MeasureTheory















end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open Set



























section










































end










end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM


end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u v

section SpatialDerivatives
variable {A E W : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

end SpatialDerivatives

section CompactFamily
variable {α : Type v} {E : Type u} [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
  [ProperSpace E] [CompleteSpace W]

end CompactFamily

variable {E W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]




end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM















end RVM
end


namespace RVM



end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

def SlabTimeContinuousL2 (T : ℝ) (F : Field) : Prop :=
  ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 T) ∧
    ∀ t∈Icc 0 T, (F₂ t : Vec → Vec)=ᵐ[volume] (fun x => F (t,x))




end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM






end RVM
end


namespace RVM


lemma derivWithin_Ici_eq_Icc_of_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : ℝ → W) {t T : ℝ} (ht : t<T) :
    derivWithin f (Ici 0) t=derivWithin f (Icc 0 T) t := by
  apply derivWithin_congr_set
  filter_upwards [Iio_mem_nhds ht] with r hr
  change (0≤r) = (0≤r ∧ r≤T)
  exact propext ⟨fun h => ⟨h,hr.le⟩,fun h => h.1⟩





end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

section

universe u

variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

end

section
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞} {J : Set ℝ}

end

universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}

end


open scoped Topology

section


section
universe u
section Differentiation
variable {H A W : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {S : Set H} {F : H → A → W} {D : H → A → H →L[ℝ] W}

end Differentiation

variable {H V A : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {S : Set H} (hSc : IsClosed S) (hSv : Convex ℝ S) (hSu : UniqueDiffOn ℝ S)

include hv hSc hSv hSu in

end

universe u
variable {U V A : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ] {v : A → V} (hv : Continuous v)
  {T : ℝ} (hT : 0<T) (n : ℕ)

end


universe u
variable {U W : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {J : Set ℝ} {F G : ℝ × U → W}

omit [ProperSpace U] [CompleteSpace W] in
lemma SpatialJetRegular.compactTimeFamily_g1 (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hsub : Icc a b ⊆ J) :
    SmoothCompactFamily (fun t : Icc a b => fun x => F (t,x)) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨fun t => hF.1 t (hsub t.property),fun j => ?_⟩
  exact (hF.2 j).continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)
    (fun p => hsub p.2.property)

omit [CompleteSpace W] in
lemma SpatialJetRegular.hasFDerivAt_timeIntegral_g1 (hF : SpatialJetRegular 0 J F)
    {a b : ℝ} (hab : a≤b) (hsub : Icc a b ⊆ J) (x : U) :
    HasFDerivAt (fun y => ∫ r in a..b, F (r,y))
      (∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x) x := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let : IsFiniteMeasure (volume : Measure (Icc a b)) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have hh := hasFDerivAt_integral_smoothFamily (volume : Measure (Icc a b))
    (hF.compactTimeFamily_g1 hsub) x
  have he (y : U) : (∫ r : Icc a b, F ((r:ℝ),y)) = ∫ r in a..b, F (r,y) := by
    rw [integral_subtype measurableSet_Icc (fun r => F (r,y)),integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have he' : (∫ r : Icc a b, fderiv ℝ (fun y => F ((r:ℝ),y)) x) =
      ∫ r in a..b, fderiv ℝ (fun y => F (r,y)) x := by
    rw [integral_subtype measurableSet_Icc (fun r => fderiv ℝ (fun y => F (r,y)) x),
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hab]
  simpa only [he,he'] using hh



end RVM

end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory Asymptotics
open scoped Topology ContDiff Convex

namespace RVM

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM
universe u
variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [ProperSpace U]

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

lemma spatialJetRegular_current_g1 {T : ℝ} (hT : 0<T) (n : ℕ) {s : Solution}
    (hf : SpatialJetRegular n (Icc 0 T) s.f)
    (hc : ∃ K : Set Phase, IsCompact K ∧ ∀ t∈Icc 0 T, tsupport (fun z => s.f (t,z)) ⊆ K) :
    SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Vec => current (fun z => s.f (p.1,z)) p.2) := by
  obtain ⟨P,hP,hzero⟩ := compact_particle_velocity_bound hc
  let K := closedBall (0:Vec) P
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure (volume : Measure K) := ⟨by
    rw [Measure.Subtype.volume_univ isClosed_closedBall.measurableSet.nullMeasurableSet]
    exact (isCompact_closedBall (0:Vec) P).measure_lt_top⟩
  have hv : SpatialJetRegular n (Icc 0 T) (fun p : ℝ × Phase => velocity p.2.2) :=
    spatialJetRegular_fixed (contDiff_velocity.comp contDiff_snd)
  have hG := hf.bilinear hv (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Vec →L[ℝ] Vec)
  have hi := hG.integral_compact (μ:=(volume : Measure K)) continuous_subtype_val hT n
  apply hi.congr
  intro p hp
  change current (fun z => s.f (p.1,z)) p.2=∫ a : K, s.f (p.1,p.2,(a:Vec)) • velocity a
  rw [integral_subtype (show MeasurableSet K from isClosed_closedBall.measurableSet)
    (f:=fun v : Vec => s.f (p.1,p.2,v) • velocity v)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  have hv' : P<‖v‖ := by simpa only [K,mem_closedBall,dist_zero_right,not_le] using hv
  simp only [hzero p.1 hp p.2 v hv',zero_smul]


end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

def BoundedSpatiallySmoothSlab {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : ℝ) (F : ℝ × U → W) : Prop :=
  SpatiallySmoothSlab T F ∧ ∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) T, ∀ x,
    ‖iteratedFDeriv ℝ k (fun y => F (t,y)) x‖≤C












end RVM
end


namespace RVM

def timePaste {U W : Type*} (T : ℝ) (F G : ℝ × U → W) (p : ℝ × U) : W :=
  if p.1≤T then F p else G (p.1-T,p.2)

lemma timePaste_left {U W : Type*} (T : ℝ) (F G : ℝ × U → W) {t : ℝ} (ht : t≤T) :
    (fun x => timePaste T F G (t,x))=(fun x => F (t,x)) := by
  funext x; simp [timePaste,ht]

lemma timePaste_right {U W : Type*} (T : ℝ) (F G : ℝ × U → W)
    (hjoin : ∀ x, F (T,x)=G (0,x)) {t : ℝ} (ht : T≤t) :
    (fun x => timePaste T F G (t,x))=(fun x => G (t-T,x)) := by
  funext x
  by_cases hh : t≤T
  · have he : t=T := le_antisymm hh ht
    subst t; simp [timePaste,hjoin]
  · simp [timePaste,hh]

lemma continuousOn_timePaste {U W : Type*} [TopologicalSpace U] [TopologicalSpace W]
    {T S : ℝ} (_ : 0≤T) (_ : 0≤S) {F G : ℝ × U → W}
    (hF : ContinuousOn F {p | p.1∈Icc 0 T}) (hG : ContinuousOn G {p | p.1∈Icc 0 S})
    (hjoin : ∀ x, F (T,x)=G (0,x)) :
    ContinuousOn (timePaste T F G) {p | p.1∈Icc 0 (T+S)} := by
  let A : Set (ℝ × U) := {p | p.1≤T}
  have hA : IsClosed A := isClosed_le continuous_fst continuous_const
  have hF' : ContinuousOn F ({p | p.1∈Icc 0 (T+S)}∩A) :=
    hF.mono (fun p hp => ⟨hp.1.1,hp.2⟩)
  have hG' : ContinuousOn (fun p : ℝ × U => G (p.1-T,p.2))
      ({p | p.1∈Icc 0 (T+S)}∩{p | T≤p.1}) := by
    apply hG.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn
    intro p hp
    change p.1-T∈Icc 0 S
    exact ⟨sub_nonneg.mpr hp.2,by linarith [hp.1.2]⟩
  have hleft : IsClosed ({p : ℝ × U | p.1∈Icc 0 (T+S)}∩A) :=
    ((isClosed_Icc).preimage continuous_fst).inter hA
  have hright : IsClosed ({p : ℝ × U | p.1∈Icc 0 (T+S)}∩{p | T≤p.1}) :=
    ((isClosed_Icc).preimage continuous_fst).inter (isClosed_le continuous_const continuous_fst)
  have h1 : ContinuousOn (timePaste T F G) ({p | p.1∈Icc 0 (T+S)}∩A) :=
    hF'.congr (fun p hp => by change (if p.1≤T then F p else G (p.1-T,p.2))=F p; exact if_pos hp.2)
  have h2 : ContinuousOn (timePaste T F G) ({p | p.1∈Icc 0 (T+S)}∩{p | T≤p.1}) :=
    hG'.congr (fun p hp => congrFun (timePaste_right T F G hjoin hp.2) p.2)
  have hu := h1.union_of_isClosed h2 hleft hright
  have he : ({p : ℝ × U | p.1∈Icc 0 (T+S)}∩A)∪
      ({p | p.1∈Icc 0 (T+S)}∩{p | T≤p.1})={p | p.1∈Icc 0 (T+S)} := by
    ext p
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq,A]
    exact ⟨fun h => h.elim And.left And.left,fun h => (le_total p.1 T).elim
      (fun hh => Or.inl ⟨h,hh⟩) (fun hh => Or.inr ⟨h,hh⟩)⟩
  rwa [he] at hu

lemma spatiallySmoothSlab_timePaste {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T S : ℝ} (hT : 0≤T) (hS : 0≤S)
    {F G : ℝ × U → W} (hF : SpatiallySmoothSlab T F) (hG : SpatiallySmoothSlab S G)
    (hjoin : ∀ x, F (T,x)=G (0,x)) : SpatiallySmoothSlab (T+S) (timePaste T F G) := by
  have he (t : ℝ) : (fun x => timePaste T F G (t,x))=
      if t≤T then (fun x => F (t,x)) else (fun x => G (t-T,x)) := by
    split_ifs <;> funext x <;> simp_all [timePaste]
  refine ⟨?_,?_⟩
  · intro t ht
    rw [he]
    split_ifs with hh
    · exact hF.1 t ⟨ht.1,hh⟩
    · exact hG.1 (t-T) ⟨by linarith,by linarith [ht.2]⟩
  · intro k
    have hj : ∀ x, iteratedFDeriv ℝ k (fun y => F (T,y)) x=
        iteratedFDeriv ℝ k (fun y => G (0,y)) x := by
      intro x; rw [show (fun y => F (T,y))=(fun y => G (0,y)) from funext hjoin]
    have hh := continuousOn_timePaste hT hS (hF.2 k) (hG.2 k) hj
    convert hh using 1
    funext p
    rw [he]
    simp only [timePaste]
    split_ifs <;> rfl

lemma boundedSpatiallySmoothSlab_timePaste {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {T S : ℝ} (hT : 0≤T) (hS : 0≤S)
    {F G : ℝ × U → W} (hF : BoundedSpatiallySmoothSlab T F) (hG : BoundedSpatiallySmoothSlab S G)
    (hjoin : ∀ x, F (T,x)=G (0,x)) : BoundedSpatiallySmoothSlab (T+S) (timePaste T F G) := by
  refine ⟨spatiallySmoothSlab_timePaste hT hS hF.1 hG.1 hjoin,?_⟩
  intro k
  obtain ⟨A,hA,hAb⟩ := hF.2 k
  obtain ⟨B,hB,hBb⟩ := hG.2 k
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro t ht x
  by_cases hh : t≤T
  · rw [timePaste_left T F G hh]
    exact (hAb t ⟨ht.1,hh⟩ x).trans (le_max_left _ _)
  · rw [timePaste_right T F G hjoin (le_of_not_ge hh)]
    exact (hBb (t-T) ⟨by linarith,by linarith [ht.2]⟩ x).trans (le_max_right _ _)

lemma hasDerivWithinAt_timePaste {U W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T S : ℝ} (hT : 0≤T) (hS : 0≤S) {F G P Q : ℝ × U → W}
    (hF : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => F (r,x)) (P (t,x)) (Icc 0 T) t)
    (hG : ∀ t∈Icc 0 S, ∀ x, HasDerivWithinAt (fun r => G (r,x)) (Q (t,x)) (Icc 0 S) t)
    (hjoin : ∀ x, F (T,x)=G (0,x)) (hDjoin : ∀ x, P (T,x)=Q (0,x))
    {t : ℝ} (ht : t∈Icc 0 (T+S)) (x : U) :
    HasDerivWithinAt (fun r => timePaste T F G (r,x)) (timePaste T P Q (t,x)) (Icc 0 (T+S)) t := by
  have hleft (u : ℝ) (hu : u∈Icc 0 T) :
      HasDerivWithinAt (fun r => timePaste T F G (r,x)) (timePaste T P Q (u,x)) (Icc 0 T) u := by
    rw [congrFun (timePaste_left T P Q hu.2) x]
    exact (hF u hu x).congr (fun r hr => congrFun (timePaste_left T F G hr.2) x)
      (congrFun (timePaste_left T F G hu.2) x)
  have hright (u : ℝ) (hu : u∈Icc T (T+S)) :
      HasDerivWithinAt (fun r => timePaste T F G (r,x)) (timePaste T P Q (u,x)) (Icc T (T+S)) u := by
    have hv : u-T∈Icc 0 S := ⟨sub_nonneg.mpr hu.1,by linarith [hu.2]⟩
    have hh := (hG (u-T) hv x).scomp u ((hasDerivAt_id u).sub_const T).hasDerivWithinAt
      (show MapsTo (fun r => r-T) (Icc T (T+S)) (Icc 0 S) from
        fun r hr => ⟨sub_nonneg.mpr hr.1,by linarith [hr.2]⟩)
    simp only [one_smul] at hh
    rw [congrFun (timePaste_right T P Q hDjoin hu.1) x]
    exact hh.congr (fun r hr => congrFun (timePaste_right T F G hjoin hr.1) x)
      (congrFun (timePaste_right T F G hjoin hu.1) x)
  rcases lt_trichotomy t T with hlt|heq|hgt
  · apply (hleft t ⟨ht.1,hlt.le⟩).congr_set
    filter_upwards [Iio_mem_nhds hlt] with r hr
    exact propext ⟨fun h => ⟨h.1,by linarith [h.2]⟩,fun h => ⟨h.1,hr.le⟩⟩
  · subst t
    have hh := (hleft T ⟨hT,le_rfl⟩).union (hright T ⟨le_rfl,by linarith⟩)
    have he : Icc (0:ℝ) T∪Icc T (T+S)=Icc 0 (T+S) := by
      ext r
      simp only [mem_union,mem_Icc]
      constructor
      · rintro (hr|hr) <;> constructor <;> linarith [hr.1,hr.2]
      · intro hr
        exact (le_total r T).elim (fun h => Or.inl ⟨hr.1,h⟩) (fun h => Or.inr ⟨h,hr.2⟩)
    rwa [he] at hh
  · apply (hright t ⟨hgt.le,ht.2⟩).congr_set
    filter_upwards [Ioi_mem_nhds hgt] with r hr
    exact propext ⟨fun h => ⟨by linarith [h.1],h.2⟩,fun h => ⟨hr.le,h.2⟩⟩

lemma slabTimeContinuousL2_timePaste {T S : ℝ} (hT : 0≤T) (hS : 0≤S)
    {F G : Field} (hF : SlabTimeContinuousL2 T F) (hG : SlabTimeContinuousL2 S G)
    (hjoin : ∀ x, F (T,x)=G (0,x)) : SlabTimeContinuousL2 (T+S) (timePaste T F G) := by
  obtain ⟨F₂,hFc,hFe⟩ := hF
  obtain ⟨G₂,hGc,hGe⟩ := hG
  have hj : F₂ T=G₂ 0 := by
    apply Lp.ext
    filter_upwards [hFe T ⟨hT,le_rfl⟩,hGe 0 ⟨le_rfl,hS⟩] with x hf hg
    exact hf.trans ((hjoin x).trans hg.symm)
  let U := timePaste T (fun p : ℝ × Unit => F₂ p.1) (fun p => G₂ p.1)
  have hc : ContinuousOn U {p | p.1∈Icc 0 (T+S)} :=
    continuousOn_timePaste hT hS (hFc.comp continuous_fst.continuousOn (fun _ h => h))
      (hGc.comp continuous_fst.continuousOn (fun _ h => h)) (fun _ => hj)
  refine ⟨fun t => U (t,()),hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h),?_⟩
  intro t ht
  by_cases hh : t≤T
  · dsimp only [U,timePaste]
    simp only [hh,ite_true]
    exact hFe t ⟨ht.1,hh⟩
  · dsimp only [U,timePaste]
    simp only [hh,ite_false]
    exact hGe (t-T) ⟨by linarith,by linarith [ht.2]⟩

end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]
def EquationsBefore (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t, 0 ≤ t → t < H →
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Ici 0) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Ici 0) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Ici 0) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)

structure SmoothClassicalPrefix (σ : Species ι) (d : Datum ι) (s : Solution ι) (H : ℝ) : Prop where
  f_smooth : ∀ b, ContDiffOn ℝ ∞ (s.f b) (particleSlab H)
  E_smooth : ContDiffOn ℝ ∞ s.E (fieldSlab H)
  B_smooth : ContDiffOn ℝ ∞ s.B (fieldSlab H)
  nonnegative : ∀ t ∈ Icc 0 H, ∀ b z, 0 ≤ s.f b (t,z)
  E_L2 : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 H) ∧
    ∀ t ∈ Icc 0 H, (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => s.E (t,x))
  B_L2 : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn F₂ (Icc 0 H) ∧
    ∀ t ∈ Icc 0 H, (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => s.B (t,x))
  compact : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t ∈ Icc 0 H, tsupport (fun z => s.f b (t,z)) ⊆ K
  equations : EquationsBefore σ s H
  initial_f : ∀ b z, s.f b (0,z)=d.f₀ b z
  initial_E : ∀ x, s.E (0,x)=d.E₀ x
  initial_B : ∀ x, s.B (0,x)=d.B₀ x

structure BoundedClassicalPrefix (σ : Species ι) (d : Datum ι) (s : Solution ι) (T : ℝ) : Prop where
  classical : SmoothClassicalPrefix σ d s T
  closed_equations : SlabEquations σ s T
  f_jets : ∀ b, RVM.BoundedSpatiallySmoothSlab T (s.f b)
  E_jets : RVM.BoundedSpatiallySmoothSlab T s.E
  B_jets : RVM.BoundedSpatiallySmoothSlab T s.B

def timeSliceDatum (s : Solution ι) (t : ℝ) : Datum ι :=
  ⟨fun b z => s.f b (t,z),fun x => s.E (t,x),fun x => s.B (t,x)⟩


end
end OAI.RVMS

end

section

namespace OAI

noncomputable section

section

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

end RVM
end


namespace RVM











end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}

lemma SlabEquations.equationsBefore {s : Solution ι} {T : ℝ} (h : SlabEquations σ s T) :
    EquationsBefore σ s T := by
  intro t ht htT
  simpa only [RVM.derivWithin_Ici_eq_Icc_of_lt _ htT] using h t ⟨ht,htT.le⟩

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {d : Datum ι}

lemma hasDeriv_particle {s : Solution ι} {T : ℝ} (b : ι) (hfc : ContDiffOn ℝ 1 (s.f b) (particleSlab T))
    (heq : SlabEquations σ s T) (hf : RVM.SpatiallySmoothSlab T (s.f b)) {t : ℝ} (ht : t∈Icc 0 T) (z : Phase) :
    HasDerivWithinAt (fun r => s.f b (r,z)) (msParticleRHS σ s b (t,z)) (Icc 0 T) t := by
  have he := (heq t ht).1 b z.1 z.2
  have hdiff := (hf.1 t ht).differentiable (by simp) z
  simp only [spatialPartial] at he
  simp only [show basis = RVM.basis from rfl] at he
  rw [← RVM.clm_sum_basis,← RVM.clm_sum_basis,add_assoc,RVM.fderiv_phase_split hdiff] at he
  have hderiv := (RVM.differentiableWithinAt_slab_time hfc ht z).hasDerivWithinAt
  have hv : derivWithin (fun r => s.f b (r,z)) (Icc 0 T) t=msParticleRHS σ s b (t,z) := by
    unfold msParticleRHS
    simp only [RVM.lorentzField,RVM.lorentzPhase,RVM.cross_smul_right,← smul_add]
    exact eq_neg_of_add_eq_zero_left he
  rwa [hv] at hderiv

lemma hasDeriv_electric {s : Solution ι} {T : ℝ} (hEc : ContDiffOn ℝ 1 s.E (fieldSlab T))
    (heq : SlabEquations σ s T) (hB : RVM.SpatiallySmoothSlab T s.B) {t : ℝ} (ht : t∈Icc 0 T) (x : Vec) :
    HasDerivWithinAt (fun r => s.E (r,x)) (msElectricRHS σ s (t,x)) (Icc 0 T) t := by
  have he := (heq t ht).2.1 x
  change _ - RVM.curl (fun y => s.B (t,y)) x = _ at he
  rw [RVM.curl_eq_curlMap ((hB.1 t ht).differentiable (by simp))] at he
  have hderiv := (RVM.differentiableWithinAt_slab_time hEc ht x).hasDerivWithinAt
  have hv : derivWithin (fun r => s.E (r,x)) (Icc 0 T) t=msElectricRHS σ s (t,x) := by
    unfold msElectricRHS
    rw [sub_eq_iff_eq_add] at he
    rw [he]; abel
  rwa [hv] at hderiv

lemma hasDeriv_magnetic {s : Solution ι} {T : ℝ} (hBc : ContDiffOn ℝ 1 s.B (fieldSlab T))
    (heq : SlabEquations σ s T) (hE : RVM.SpatiallySmoothSlab T s.E) {t : ℝ} (ht : t∈Icc 0 T) (x : Vec) :
    HasDerivWithinAt (fun r => s.B (r,x)) (msMagneticRHS s (t,x)) (Icc 0 T) t := by
  have he := (heq t ht).2.2.1 x
  change _ + RVM.curl (fun y => s.E (t,y)) x = _ at he
  rw [RVM.curl_eq_curlMap ((hE.1 t ht).differentiable (by simp))] at he
  have hderiv := (RVM.differentiableWithinAt_slab_time hBc ht x).hasDerivWithinAt
  have hv : derivWithin (fun r => s.B (r,x)) (Icc 0 T) t=msMagneticRHS s (t,x) :=
    eq_neg_of_add_eq_zero_left he
  rwa [hv] at hderiv

lemma slabEquations_of_derivs {s : Solution ι} {T : ℝ} (hT : 0<T)
    (hf : ∀ b, RVM.SpatiallySmoothSlab T (s.f b)) (hE : RVM.SpatiallySmoothSlab T s.E) (hB : RVM.SpatiallySmoothSlab T s.B)
    (hft : ∀ b, ∀ t∈Icc 0 T, ∀ z, HasDerivWithinAt (fun r => s.f b (r,z)) (msParticleRHS σ s b (t,z)) (Icc 0 T) t)
    (hEt : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => s.E (r,x)) (msElectricRHS σ s (t,x)) (Icc 0 T) t)
    (hBt : ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (fun r => s.B (r,x)) (msMagneticRHS s (t,x)) (Icc 0 T) t)
    (hgauss : ∀ t∈Icc 0 T, (∀ x, divergence (fun y => s.E (t,y)) x=rho σ (fun a z => s.f a (t,z)) x) ∧
      (∀ x, divergence (fun y => s.B (t,y)) x=0)) : SlabEquations σ s T := by
  intro t ht
  refine ⟨?_,?_,?_,(hgauss t ht).1,(hgauss t ht).2⟩
  · intro b x v
    rw [(hft b t ht (x,v)).derivWithin (uniqueDiffOn_Icc hT t ht)]
    simp only [spatialPartial, show basis = RVM.basis from rfl]
    rw [←RVM.clm_sum_basis,←RVM.clm_sum_basis,add_assoc,RVM.fderiv_phase_split (((hf b).1 t ht).differentiable (by simp) (x,v))]
    unfold msParticleRHS
    simp only [RVM.lorentzField,RVM.lorentzPhase,RVM.cross_smul_right,← smul_add]
    exact neg_add_cancel _
  · intro x
    rw [(hEt t ht x).derivWithin (uniqueDiffOn_Icc hT t ht)]
    change _ - RVM.curl (fun y => s.B (t,y)) x = _
    rw [RVM.curl_eq_curlMap ((hB.1 t ht).differentiable (by simp))]
    dsimp only [msElectricRHS]; abel
  · intro x
    rw [(hBt t ht x).derivWithin (uniqueDiffOn_Icc hT t ht)]
    change _ + RVM.curl (fun y => s.E (t,y)) x = _
    rw [RVM.curl_eq_curlMap ((hE.1 t ht).differentiable (by simp))]
    exact neg_add_cancel _

def pasteSolution (T : ℝ) (s a : Solution ι) : Solution ι :=
  ⟨fun b => RVM.timePaste T (s.f b) (a.f b),RVM.timePaste T s.E a.E,RVM.timePaste T s.B a.B⟩

lemma rhs_congr {s a : Solution ι} {t r : ℝ}
    (hf : ∀ b, (fun z => s.f b (t,z))=(fun z => a.f b (r,z)))
    (hE : (fun x => s.E (t,x))=(fun x => a.E (r,x)))
    (hB : (fun x => s.B (t,x))=(fun x => a.B (r,x))) :
    (∀ b z, msParticleRHS σ s b (t,z)=msParticleRHS σ a b (r,z)) ∧
    (∀ x, msElectricRHS σ s (t,x)=msElectricRHS σ a (r,x)) ∧
    (∀ x, msMagneticRHS s (t,x)=msMagneticRHS a (r,x)) := by
  have hEv := congrFun hE
  have hBv := congrFun hB
  refine ⟨?_,?_,?_⟩
  · intro b z
    simp only [msParticleRHS,RVM.lorentzField,hf b,hEv,hBv]
  · intro x
    have hf' : (fun c z => s.f c (t,z)) = (fun c z => a.f c (r,z)) := funext fun c => hf c
    simp only [msElectricRHS,hB]
    rw [hf']
  · intro x
    simp only [msMagneticRHS,hE]

lemma pasteSolution_rhs (T : ℝ) (s a : Solution ι) :
    (∀ b, msParticleRHS σ (pasteSolution T s a) b=RVM.timePaste T (msParticleRHS σ s b) (msParticleRHS σ a b)) ∧
    msElectricRHS σ (pasteSolution T s a)=RVM.timePaste T (msElectricRHS σ s) (msElectricRHS σ a) ∧
    msMagneticRHS (pasteSolution T s a)=RVM.timePaste T (msMagneticRHS s) (msMagneticRHS a) := by
  have hh (t : ℝ) :
      (∀ b z, msParticleRHS σ (pasteSolution T s a) b (t,z)=RVM.timePaste T (msParticleRHS σ s b) (msParticleRHS σ a b) (t,z)) ∧
      (∀ x, msElectricRHS σ (pasteSolution T s a) (t,x)=RVM.timePaste T (msElectricRHS σ s) (msElectricRHS σ a) (t,x)) ∧
      (∀ x, msMagneticRHS (pasteSolution T s a) (t,x)=RVM.timePaste T (msMagneticRHS s) (msMagneticRHS a) (t,x)) := by
    by_cases ht : t≤T
    · have he := rhs_congr (σ:=σ) (s:=pasteSolution T s a) (a:=s)
        (fun b => RVM.timePaste_left T (s.f b) (a.f b) ht) (RVM.timePaste_left T s.E a.E ht) (RVM.timePaste_left T s.B a.B ht)
      simpa only [RVM.timePaste,ht,ite_true] using he
    · have hf (b : ι) : (fun z => (pasteSolution T s a).f b (t,z))=(fun z => a.f b (t-T,z)) := by
        funext z; simp [pasteSolution,RVM.timePaste,ht]
      have hE : (fun x => (pasteSolution T s a).E (t,x))=(fun x => a.E (t-T,x)) := by
        funext x; simp [pasteSolution,RVM.timePaste,ht]
      have hB : (fun x => (pasteSolution T s a).B (t,x))=(fun x => a.B (t-T,x)) := by
        funext x; simp [pasteSolution,RVM.timePaste,ht]
      simpa only [RVM.timePaste,ht,ite_false] using rhs_congr (σ:=σ) hf hE hB
  exact ⟨fun b => funext fun p => (hh p.1).1 b p.2,funext fun p => (hh p.1).2.1 p.2,
    funext fun p => (hh p.1).2.2 p.2⟩

lemma BoundedClassicalPrefix.paste {s a : Solution ι} {T S : ℝ}
    (hT : 0<T) (hS : 0<S) (hs : BoundedClassicalPrefix σ d s T)
    (ha : BoundedClassicalPrefix σ (timeSliceDatum s T) a S) :
    BoundedClassicalPrefix σ d (pasteSolution T s a) (T+S) := by
  have hjf (b : ι) (z : Phase) : s.f b (T,z)=a.f b (0,z) := (ha.classical.initial_f b z).symm
  have hjE (x : Vec) : s.E (T,x)=a.E (0,x) := (ha.classical.initial_E x).symm
  have hjB (x : Vec) : s.B (T,x)=a.B (0,x) := (ha.classical.initial_B x).symm
  have hf (b : ι) := RVM.boundedSpatiallySmoothSlab_timePaste hT.le hS.le (hs.f_jets b) (ha.f_jets b) (hjf b)
  have hE := RVM.boundedSpatiallySmoothSlab_timePaste hT.le hS.le hs.E_jets ha.E_jets hjE
  have hB := RVM.boundedSpatiallySmoothSlab_timePaste hT.le hS.le hs.B_jets ha.B_jets hjB
  have hjR := rhs_congr (σ:=σ) (fun b => funext (hjf b)) (funext hjE) (funext hjB)
  have hR := pasteSolution_rhs (σ:=σ) T s a
  have c1f {u : Solution ι} {U : ℝ} {e : Datum ι} (hu : BoundedClassicalPrefix σ e u U) (b : ι) :
      ContDiffOn ℝ 1 (u.f b) (particleSlab U) := (hu.classical.f_smooth b).of_le (by simp)
  have hft (b : ι) (t : ℝ) (ht : t∈Icc 0 (T+S)) (z : Phase) :
      HasDerivWithinAt (fun r => (pasteSolution T s a).f b (r,z))
        (msParticleRHS σ (pasteSolution T s a) b (t,z)) (Icc 0 (T+S)) t := by
    rw [hR.1 b]
    exact RVM.hasDerivWithinAt_timePaste hT.le hS.le
      (fun u hu w => hasDeriv_particle b (c1f hs b) hs.closed_equations (hs.f_jets b).1 hu w)
      (fun u hu w => hasDeriv_particle b (c1f ha b) ha.closed_equations (ha.f_jets b).1 hu w)
      (hjf b) (hjR.1 b) ht z
  have hEt (t : ℝ) (ht : t∈Icc 0 (T+S)) (x : Vec) :
      HasDerivWithinAt (fun r => (pasteSolution T s a).E (r,x))
        (msElectricRHS σ (pasteSolution T s a) (t,x)) (Icc 0 (T+S)) t := by
    rw [hR.2.1]
    exact RVM.hasDerivWithinAt_timePaste hT.le hS.le
      (fun u hu y => hasDeriv_electric (hs.classical.E_smooth.of_le (by simp)) hs.closed_equations hs.B_jets.1 hu y)
      (fun u hu y => hasDeriv_electric (ha.classical.E_smooth.of_le (by simp)) ha.closed_equations ha.B_jets.1 hu y)
      hjE hjR.2.1 ht x
  have hBt (t : ℝ) (ht : t∈Icc 0 (T+S)) (x : Vec) :
      HasDerivWithinAt (fun r => (pasteSolution T s a).B (r,x))
        (msMagneticRHS (pasteSolution T s a) (t,x)) (Icc 0 (T+S)) t := by
    rw [hR.2.2]
    exact RVM.hasDerivWithinAt_timePaste hT.le hS.le
      (fun u hu y => hasDeriv_magnetic (hs.classical.B_smooth.of_le (by simp)) hs.closed_equations hs.E_jets.1 hu y)
      (fun u hu y => hasDeriv_magnetic (ha.classical.B_smooth.of_le (by simp)) ha.closed_equations ha.E_jets.1 hu y)
      hjB hjR.2.2 ht x
  have hc : ∃ K : Set Phase, IsCompact K ∧ ∀ b, ∀ t∈Icc 0 (T+S),
      tsupport (fun z => (pasteSolution T s a).f b (t,z)) ⊆ K := by
    obtain ⟨K,hK,hKb⟩ := hs.classical.compact
    obtain ⟨L,hL,hLb⟩ := ha.classical.compact
    refine ⟨K∪L,hK.union hL,?_⟩
    intro b t ht
    change tsupport (fun z => RVM.timePaste T (s.f b) (a.f b) (t,z)) ⊆ K∪L
    by_cases hh : t≤T
    · rw [RVM.timePaste_left T (s.f b) (a.f b) hh]
      exact (hKb b t ⟨ht.1,hh⟩).trans subset_union_left
    · rw [RVM.timePaste_right T (s.f b) (a.f b) (hjf b) (le_of_not_ge hh)]
      exact (hLb b (t-T) ⟨by linarith,by linarith [ht.2]⟩).trans subset_union_right
  have heq : SlabEquations σ (pasteSolution T s a) (T+S) := by
    apply slabEquations_of_derivs (add_pos hT hS) (fun b => (hf b).1) hE.1 hB.1 hft hEt hBt
    intro t ht
    change (∀ x, divergence (fun y => RVM.timePaste T s.E a.E (t,y)) x=
      rho σ (fun c z => RVM.timePaste T (s.f c) (a.f c) (t,z)) x) ∧
      (∀ x, divergence (fun y => RVM.timePaste T s.B a.B (t,y)) x=0)
    by_cases hh : t≤T
    · have hfc : (fun c z => RVM.timePaste T (s.f c) (a.f c) (t,z)) = (fun c z => s.f c (t,z)) :=
        funext fun c => RVM.timePaste_left T (s.f c) (a.f c) hh
      rw [RVM.timePaste_left T s.E a.E hh,hfc,RVM.timePaste_left T s.B a.B hh]
      exact ⟨(hs.closed_equations t ⟨ht.1,hh⟩).2.2.2.1,(hs.closed_equations t ⟨ht.1,hh⟩).2.2.2.2⟩
    · have hfc : (fun c z => RVM.timePaste T (s.f c) (a.f c) (t,z)) = (fun c z => a.f c (t-T,z)) :=
        funext fun c => RVM.timePaste_right T (s.f c) (a.f c) (hjf c) (le_of_not_ge hh)
      rw [RVM.timePaste_right T s.E a.E hjE (le_of_not_ge hh),hfc,
        RVM.timePaste_right T s.B a.B hjB (le_of_not_ge hh)]
      have hu : t-T∈Icc 0 S := ⟨by linarith,by linarith [ht.2]⟩
      exact ⟨(ha.closed_equations (t-T) hu).2.2.2.1,(ha.closed_equations (t-T) hu).2.2.2.2⟩
  have c1 : (∀ b, ContDiffOn ℝ 1 ((pasteSolution T s a).f b) (particleSlab (T+S))) ∧
      ContDiffOn ℝ 1 (pasteSolution T s a).E (fieldSlab (T+S)) ∧
      ContDiffOn ℝ 1 (pasteSolution T s a).B (fieldSlab (T+S)) := by
    have hh (n : ℕ) : (∀ b, RVM.SpatialJetRegular n (Icc 0 (T+S)) ((pasteSolution T s a).f b)) ∧
        RVM.SpatialJetRegular n (Icc 0 (T+S)) (pasteSolution T s a).E ∧
        RVM.SpatialJetRegular n (Icc 0 (T+S)) (pasteSolution T s a).B := by
      induction n with
      | zero => exact ⟨fun b => (hf b).1.spatialJetRegular,hE.1.spatialJetRegular,hB.1.spatialJetRegular⟩
      | succ n ih =>
        exact ⟨fun b => RVM.spatialJetRegular_succ (add_pos hT hS) n (ih.1 b)
            (msParticleRHS_regular b (ih.1 b) ih.2.1 ih.2.2) (hft b),
          RVM.spatialJetRegular_succ (add_pos hT hS) n ih.2.1 (msElectricRHS_regular (add_pos hT hS) n ih.1 ih.2.2 hc) hEt,
          RVM.spatialJetRegular_succ (add_pos hT hS) n ih.2.2 (msMagneticRHS_regular ih.2.1) hBt⟩
    exact ⟨fun b => ((hh 1).1 b).regular,(hh 1).2.1.regular,(hh 1).2.2.regular⟩
  obtain ⟨hfs,hEs,hBs⟩ := smooth_of_bounded_c1 (add_pos hT hS) c1.1 c1.2.1 c1.2.2 heq hc
    (fun b => (hf b).1) hE.1 hB.1
  refine ⟨⟨hfs,hEs,hBs,?_,RVM.slabTimeContinuousL2_timePaste hT.le hS.le hs.classical.E_L2 ha.classical.E_L2 hjE,
    RVM.slabTimeContinuousL2_timePaste hT.le hS.le hs.classical.B_L2 ha.classical.B_L2 hjB,hc,heq.equationsBefore,?_,?_,?_⟩,
    heq,hf,hE,hB⟩
  · intro t ht b z
    change 0≤RVM.timePaste T (s.f b) (a.f b) (t,z)
    by_cases hh : t≤T
    · rw [congrFun (RVM.timePaste_left T (s.f b) (a.f b) hh) z]
      exact hs.classical.nonnegative t ⟨ht.1,hh⟩ b z
    · rw [congrFun (RVM.timePaste_right T (s.f b) (a.f b) (hjf b) (le_of_not_ge hh)) z]
      exact ha.classical.nonnegative (t-T) ⟨by linarith,by linarith [ht.2]⟩ b z
  · intro b z; exact (congrFun (RVM.timePaste_left T (s.f b) (a.f b) hT.le) z).trans (hs.classical.initial_f b z)
  · intro x; exact (congrFun (RVM.timePaste_left T s.E a.E hT.le) x).trans (hs.classical.initial_E x)
  · intro x; exact (congrFun (RVM.timePaste_left T s.B a.B hT.le) x).trans (hs.classical.initial_B x)

end
end OAI.RVMS

end

namespace PasteBridge
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter OAI
open scoped ContDiff Topology
noncomputable section
theorem spatial {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℝ} (hT : 0<T) {F : ℝ × E → W} (hf : ContDiffOn ℝ ∞ F {p | p.1∈Icc 0 T}) : RVM.SpatiallySmoothSlab T F := by
  let S : Set (ℝ × E) := {p | p.1∈Icc 0 T}
  have hu : UniqueDiffOn ℝ S := by
    have he : S = Icc 0 T ×ˢ univ := by ext p; simp [S]
    rw [he]; exact (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨fun t ht => ?_, fun n => ?_⟩
  · exact contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ht))
  · suffices h : ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2) S from h.continuousOn
    induction n with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp_contDiffOn hf
    | succ n ih =>
      let G : ℝ × E → (E [×n]→L[ℝ] W) := fun p => iteratedFDeriv ℝ n (fun x => F (p.1,x)) p.2
      change ContDiffOn ℝ ∞ G S at ih
      have he (p : ℝ × E) (hp : p∈S) : fderiv ℝ (fun x => G (p.1,x)) p.2 =
          (fderivWithin ℝ G S p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
        have hin : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
          convert (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2) using 1 <;> rfl
        exact (((ih.differentiableOn (by simp) p hp).hasFDerivWithinAt).comp_hasFDerivAt p.2 hin (Eventually.of_forall fun _ => hp)).fderiv
      simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
      apply ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) W).symm.contDiff.comp_contDiffOn
        ((ih.fderivWithin hu (m:=∞) (by simp)).clm_comp (contDiffOn_const (c:=ContinuousLinearMap.inr ℝ ℝ E)))).congr
      intro p hp; exact congrArg _ (he p hp)

theorem compactJets {T : ℝ} {F : ℝ × Phase → ℝ} (h : RVM.SpatiallySmoothSlab T F)
    {K : Set Phase} (hK : IsCompact K) (hs : ∀ t∈Icc 0 T, tsupport (fun x => F (t,x)) ⊆ K) : RVM.BoundedSpatiallySmoothSlab T F := by
  refine ⟨h,fun k => ?_⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn ((h.2 k).mono (fun p hp => hp.1))
  refine ⟨max C 0,le_max_right _ _,fun t ht x => ?_⟩
  by_cases hx : x∈K
  · exact (hC (t,x) ⟨ht,hx⟩).trans (le_max_left _ _)
  · have hz : iteratedFDeriv ℝ k (fun y => F (t,y)) x = 0 := by
      by_contra hn; exact hx (hs t ht (support_iteratedFDeriv_subset (𝕜:=ℝ) k hn))
    rw [hz,norm_zero]; exact le_max_right _ _
theorem exactPaste : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ι _ P v A D d U V hu hv s a hs ha
  let σ : RVMS.Species ι := ⟨fun i => P.charge i / (P.mass i * P.c^2),fun i => P.charge i / P.ε₀,
    fun i => div_ne_zero (P.charge_ne i) (mul_ne_zero (P.mass_pos i).ne' (pow_ne_zero _ P.c_pos.ne')),
    fun i => div_ne_zero (P.charge_ne i) P.ε₀_pos.ne', fun i => by
      have h : (P.charge i / P.ε₀) / (P.charge i / (P.mass i * P.c^2)) = P.mass i * P.c^2 / P.ε₀ := by
        field_simp [P.charge_ne i,P.ε₀_pos.ne',(P.mass_pos i).ne',P.c_pos.ne']
      rw [h]; exact div_pos (mul_pos (P.mass_pos i) (sq_pos_of_pos P.c_pos)) P.ε₀_pos⟩
  let sol (b : Solution ι) : RVMS.Solution ι := ⟨b.f,b.E,b.B⟩
  let dat (e : Datum ι) : RVMS.Datum ι := ⟨e.f₀,e.E₀,e.B₀⟩
  have lift (e : Datum ι) (T : ℝ) (ht : 0<T) (b : Solution ι) (h : A e T b) :
      RVMS.BoundedClassicalPrefix σ (dat e) (sol b) T := by
    obtain ⟨hf,hE,hB,hn,hl,hc,he,fi,ei,bi,j⟩ := h
    have eqn : RVMS.SlabEquations σ (sol b) T := he
    refine ⟨⟨hf,hE,hB,fun t h i => hn i t h,hl b.E (by simp),hl b.B (by simp),hc,eqn.equationsBefore,fi,ei,bi⟩,eqn,?_,?_,?_⟩
    · obtain ⟨K,hK,hKb⟩ := hc
      exact fun i => compactJets (spatial ht (hf i)) hK (hKb i)
    · refine ⟨spatial ht hE,fun k => ?_⟩
      obtain ⟨C,hC⟩ := j b.E (by simp) k
      exact ⟨max C 0,le_max_right _ _,fun t h x => (hC t h x).trans (le_max_left _ _)⟩
    · refine ⟨spatial ht hB,fun k => ?_⟩
      obtain ⟨C,hC⟩ := j b.B (by simp) k
      exact ⟨max C 0,le_max_right _ _,fun t h x => (hC t h x).trans (le_max_left _ _)⟩
  let b := RVMS.pasteSolution U (sol s) (sol a)
  have hb : RVMS.BoundedClassicalPrefix σ (dat d) b (U+V) := (lift d U hu s hs).paste hu hv (lift (D s U) V hv a ha)
  have c := hb.classical
  refine ⟨⟨b.f,b.E,b.B⟩,c.f_smooth,c.E_smooth,c.B_smooth,fun i t h => c.nonnegative t h i,?_,c.compact,hb.closed_equations,c.initial_f,c.initial_E,c.initial_B,?_⟩
  · intro F hF; change F∈({b.E,b.B} : Set Field) at hF
    rcases Set.mem_insert_iff.mp hF with rfl|h
    · exact c.E_L2
    · rw [Set.mem_singleton_iff] at h; subst F; exact c.B_L2
  · intro F hF k; change F∈({b.E,b.B} : Set Field) at hF
    rcases Set.mem_insert_iff.mp hF with rfl|h
    · obtain ⟨C,_,hC⟩ := hb.E_jets.2 k; exact ⟨C,hC⟩
    · rw [Set.mem_singleton_iff] at h; subst F; obtain ⟨C,_,hC⟩ := hb.B_jets.2 k; exact ⟨C,hC⟩
end
end PasteBridge
theorem leaf_main_R1_H1_R1_H1_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H3 := PasteBridge.exactPaste
end

end OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H1.R1.H1.R1.H2.R1.H3 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

namespace OMA.ProveGronwallVM
open MeasureTheory Set

lemma integral_exp_Icc (a t : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (K : ℝ) :
    ∫ r in Icc (0:ℝ) t, K * Real.exp (a * r) = K * (Real.exp (a*t) - 1) / a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun r => Real.exp r) ha.ne', integral_exp]
  simp
  field_simp

lemma step {X : Type*} (D C U K : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hK : 0 ≤ K) (u : ℝ → X → ℝ)
    (hu : ∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r))
    (hb : ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ K * Real.exp ((2*C+1) * t) - 1) :
    ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ ((D+1) + K/2) * Real.exp ((2*C+1) * t) - 1 := by
  intro t ht x
  have h := hu (fun r => K * Real.exp ((2*C+1) * r) - 1) (by fun_prop) hb t ht x
  have hfun : (fun r => 1 + (K * Real.exp ((2*C+1) * r) - 1)) = fun r => K * Real.exp ((2*C+1) * r) := by
    funext r; ring
  simp only [hfun] at h
  have hl : (0:ℝ) < 2*C+1 := by linarith
  rw [integral_exp_Icc _ _ ht.1 hl] at h
  have he : 1 ≤ Real.exp ((2*C+1) * t) := Real.one_le_exp (mul_nonneg hl.le ht.1)
  have h2 : C * (K * (Real.exp ((2*C+1)*t) - 1) / (2*C+1)) ≤ K/2 * Real.exp ((2*C+1) * t) := by
    rw [mul_div_assoc', div_le_iff₀ hl]
    have : 0 ≤ K * Real.exp ((2*C+1) * t) := mul_nonneg hK (by positivity)
    nlinarith
  nlinarith

lemma iter {X : Type*} (D C U L : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C) (hL : 0 ≤ L) (u : ℝ → X → ℝ)
    (hL' : ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ L)
    (hu : ∀ g : ℝ → ℝ, Continuous g →
        (∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤g t) →
        ∀ t∈Icc (0:ℝ) U, ∀ x, u t x≤D+C*(∫ r in Icc (0:ℝ) t, 1+g r)) (n : ℕ) :
    ∀ t∈Icc (0:ℝ) U, ∀ x, u t x ≤ (2*(D+1) + (L+1)/2^n) * Real.exp ((2*C+1) * t) - 1 := by
  induction n with
  | zero =>
    intro t ht x
    have he : 1 ≤ Real.exp ((2*C+1) * t) := Real.one_le_exp (mul_nonneg (by linarith) ht.1)
    have := hL' t ht x
    simp only [pow_zero, div_one]
    nlinarith
  | succ n ih =>
    have h := step D C U _ hD hC (by positivity) u hu ih
    intro t ht x
    have e : (D+1) + (2*(D+1) + (L+1)/2^n)/2 = 2*(D+1) + (L+1)/2^(n+1) := by
      rw [pow_succ]; field_simp; ring
    rw [← e]; exact h t ht x

theorem main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro D C H hD hC
  refine ⟨2*(D+1) * Real.exp ((2*C+1) * max H 0), by positivity, ?_⟩
  intro U hU u ⟨L, hL, hL'⟩ hu t ht x
  set E := Real.exp ((2*C+1) * t)
  have hE : 0 < E := Real.exp_pos _
  have hmono : E ≤ Real.exp ((2*C+1) * max H 0) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact le_trans ht.2 (le_trans hU (le_max_left _ _))
  have key : u t x ≤ 2*(D+1) * E := by
    by_contra hc
    rw [not_le] at hc
    have hB : 0 < (L+1) * E := by positivity
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hc) hB) (by norm_num : (1/2:ℝ) < 1)
    have h := iter D C U L hD hC hL u hL' hu n t ht x
    rw [lt_div_iff₀ hB] at hn
    have : (L+1)/2^n * E = (1/2)^n * ((L+1) * E) := by
      rw [one_div_pow]; field_simp
    nlinarith
  have := mul_le_mul_of_nonneg_left hmono (by linarith : (0:ℝ) ≤ 2*(D+1))
  linarith

end OMA.ProveGronwallVM

theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.ProveGronwallVM.main

end OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3


/-! ### Step R1.H1.R1.H1.R1.H1.R1.H4 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H4

namespace NormalizedControl
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def fNorm (g : ι → Phase → ℝ) (a : ι) (z : Phase) := (moment P a)^3 * g a (z.1,moment P a • z.2)
theorem jac {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (h : 0 < r) (g : Vec → F) : (r^3) • (∫ p : Vec, g (r • p)) = ∫ p, g p := by
  rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := h.le)]
  simp [Vec, smul_smul, h.ne']
def datum (d : Datum ι) : Datum ι := ⟨fNorm P d.f₀,d.E₀,fun x => P.c • d.B₀ x⟩
def phaseEquiv (r : ℝ) (hr : r ≠ 0) : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 r hr))
theorem partial_mul (g : Vec → ℝ) (a : ℝ) (x : Vec) (i) : partialDeriv (fun y => a * g y) x i = a * partialDeriv g x i := by
  unfold partialDeriv; change fderiv ℝ (a • g) x _ = _; rw [fderiv_const_smul_field]; rfl
theorem div_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : divergence (fun y => b • F y) x = b * divergence F x := by
  unfold divergence; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply partial_mul
theorem adm (d : Datum ι) (h : Admissible P d) : Admissible P (datum P d) := by
  obtain ⟨hf,hE,hB,e,b,de,db⟩ := h
  refine ⟨?_,hE,?_,e,b.const_smul P.c,?_,?_⟩
  · intro a
    have hm := mul_pos (P.mass_pos a) P.c_pos
    refine ⟨?_,((hf a).2.1.comp_homeomorph (phaseEquiv _ hm.ne')).smul_left (f := fun _ => (moment P a)^3),fun z => mul_nonneg (pow_nonneg hm.le _) ((hf a).2.2 _)⟩
    apply contDiff_const.mul; apply (hf a).1.comp; exact contDiff_fst.prodMk (contDiff_snd.const_smul (moment P a))
  · refine ⟨hB.1.const_smul P.c,?_⟩; intro n; obtain ⟨C,hC⟩ := hB.2 n
    refine ⟨‖P.c‖ * C,fun x => ?_⟩; change ‖iteratedFDeriv ℝ n (fun y => P.c • d.B₀ y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((contDiff_infty.mp hB.1 n).contDiffAt),norm_smul]; gcongr; apply hC
  · intro x; change divergence d.E₀ x = _; rw [de]; congr 1; unfold chargeDensity; apply Finset.sum_congr rfl; intro i _; congr 1
    change _ = ∫ v : Vec, (moment P i)^3 * d.f₀ i (x,moment P i • v)
    rw [integral_const_mul]; exact (jac _ (mul_pos (P.mass_pos i) P.c_pos) (fun v => d.f₀ i (x,v))).symm
  · intro x; change divergence (fun y => P.c • d.B₀ y) x = 0; rw [div_scale,db,mul_zero]
private lemma common {α : Type} [Fintype α] (a : α → ℝ) : ∃ J≥0, ∀ i, a i ≤ J := by
  exact ⟨∑ i, |a i|,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun i => (le_abs_self _).trans (Finset.single_le_sum (fun j (_ : j∈Finset.univ) => abs_nonneg (a j)) (Finset.mem_univ i))⟩
end
end NormalizedControl
open NormalizedControl OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped ContDiff
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro ι _ P d hd m g ctl
  have had : Admissible P g := adm P d hd
  refine ⟨had,?_⟩
  choose A hA using fun i => (had.1 i).1.continuous.bounded_above_of_compact_support (had.1 i).2.1
  choose R hR using fun i => (had.1 i).2.1.isBounded.exists_norm_le
  choose L hL using fun i => ((had.1 i).1.continuous_fderiv (by simp)).bounded_above_of_compact_support ((had.1 i).2.1.fderiv ℝ)
  choose E hE using had.2.1.2
  choose B hB using had.2.2.1.2
  obtain ⟨a,ha,hab⟩ := common A
  obtain ⟨r,hr,hrb⟩ := common R
  obtain ⟨l,hl,hlb⟩ := common L
  obtain ⟨e,he,heb⟩ := common (fun k : Fin 3 => E k)
  obtain ⟨b,hb,hbb⟩ := common (fun k : Fin 3 => B k)
  let J := a+r+l+e+b
  refine ⟨J,by positivity,fun i z => (hA i z).trans ((hab i).trans (by dsimp [J]; linarith)),fun i z hz => (hR i _ (subset_tsupport _ hz)).trans ((hrb i).trans (by dsimp [J]; linarith)),?_,?_⟩
  · intro i z w
    apply (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le (fun x _ => (had.1 i).1.differentiable (by simp) x) _ (mem_univ _) (mem_univ _)
    intro x _; exact (hL i x).trans ((hlb i).trans (by dsimp [J]; linarith))
  · intro F hF k hk x
    let j : Fin 3 := ⟨k,by omega⟩
    rcases mem_insert_iff.mp hF with rfl | h
    · exact (hE k x).trans ((heb j).trans (by dsimp [J]; linarith))
    · rw [mem_singleton_iff] at h; subst F; exact (hB k x).trans ((hbb j).trans (by dsimp [J]; linarith))

end OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H4


/-! ### Open step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 (resonant bound): the bounded term g is removable

H2core is that step with g = 0 (and no K); h2_of_core recovers the step from it. -/
namespace OMAProof.ResonantCore
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
noncomputable section

def H2core : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2)
let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2)
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
∀ H D:ℝ,0≤D→∃ C≥(0:ℝ),∀ M A:ℝ,1≤M→1≤A→∀ᶠ P:ℝ in atTop,1≤P→1≤Real.log (2+P)→
∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ e∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ e (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 (volume:Measure Vec),ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>e (t,x))→(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,(S.charge i/S.ε₀) • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
∀ i z a b I w,z∈tsupport (f i)→0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let V:=fun j y t=>(G j y t).2
let L:=Real.log (2+P)
(∀ j y,f j y≠0→∀ t∈J,1024*q (V j y t)≤P)→(∀ t∈Icc a b,q (V i z t)∈Icc (w/8) (8*w))→
(∀ j y,y∈tsupport (f j)→∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (V j y t)∈Icc (2^n/8) (8*2^n))→‖V j y b-V j y a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))→
let B:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let U:=fun t=>F t (G i z t)
let N:=∫⁻t in Icc a b,ENNReal.ofReal ‖k i • U t‖
∀(ψ:ℝ→ℝ),(∃ l:NNReal,LipschitzWith l ψ)→(∀ t,|ψ t|≤1)→(∀ t∉Icc a b,ψ t=0∧deriv ψ t=0)→(∀ t∈Icc a b,|deriv ψ t|≤D/I)→ψ T=0→
ENNReal.ofReal ‖∫t in Ioo 0 T,ψ t • U t‖≤ENNReal.ofReal (4*Real.pi)⁻¹*(ENNReal.ofReal (C*B)+ENNReal.ofReal (C*w^(-1/2:ℝ))*N)

set_option maxHeartbeats 2000000 in
lemma continuousCross : Continuous (fun z : Vec × Vec => cross z.1 z.2) := by
  apply (show ContDiff ℝ 1 _ from ?_).continuous
  apply contDiff_euclidean.mpr
  intro i;fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2);fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0);fun_prop
lemma continuousV : Continuous (fun p:Vec=>(Real.sqrt (1+‖p‖^2))⁻¹ • p) := by
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀ (fun p=>(Real.sqrt_pos.2 (show 0 < 1+‖p‖^2 by positivity)).ne')).smul continuous_id

set_option maxHeartbeats 1000000 in
theorem h2_of_core : H2core → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h ι _ S d hd
  intro q v k f H D K hD
  obtain ⟨C₀, hC₀, hC⟩ := h ι S d hd H D hD
  refine ⟨C₀ + 4 * Real.pi * max K 0, by positivity, ?_⟩
  intro M A hM hA
  filter_upwards [hC M A hM hA] with P hP
  intro hP1 hL s T G hT hTH J F hG0 hGd hsurj htr hsm hcpt hfield hinit hmax i z a b I w hz ha hb hab hI hI1 hbaI hw hwP hIP V L hcap hband hboot B U N ψ g hψL hψ1 hψout hψd hψT hg
  have key := hP hP1 hL s T G hT hTH hG0 hGd hsurj htr hsm hcpt hfield hinit hmax i z a b I w hz ha hb hab hI hI1 hbaI hw hwP hIP hcap hband hboot ψ hψL hψ1 hψout hψd hψT
  obtain ⟨l, hl⟩ := hψL
  have hψc : Continuous ψ := hl.continuous
  have hGc : ContinuousOn (G i z) J := fun t ht => (hGd i z t ht).continuousWithinAt
  have hcurve : ContinuousOn (fun t => (t, (G i z t).1)) J :=
    continuousOn_id.prodMk (continuous_fst.comp_continuousOn hGc)
  have hmaps : MapsTo (fun t => (t, (G i z t).1)) J (fieldSlab T) := fun t ht => ht
  have hEc : ContinuousOn s.E (fieldSlab T) := (hfield _ (by simp)).1.continuousOn
  have hBc : ContinuousOn s.B (fieldSlab T) := (hfield _ (by simp)).1.continuousOn
  have hUc : ContinuousOn U J := by
    have h1 : ContinuousOn (fun t => s.E (t, (G i z t).1)) J := hEc.comp hcurve hmaps
    have h2 : ContinuousOn (fun t => s.B (t, (G i z t).1)) J := hBc.comp hcurve hmaps
    have h3 : ContinuousOn (fun t => v (G i z t).2) J :=
      continuousV.comp_continuousOn (continuous_snd.comp_continuousOn hGc)
    exact h1.add (continuousCross.comp_continuousOn (h3.prodMk h2))
  by_cases hint : IntegrableOn (fun t => ψ t • (U t - g t)) (Ioo 0 T) volume
  swap
  · rw [integral_undef hint]; simp
  have hUint : IntegrableOn (fun t => ψ t • U t) (Ioo 0 T) volume :=
    ((hψc.continuousOn.smul hUc).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hgint : IntegrableOn (fun t => ψ t • g t) (Ioo 0 T) volume :=
    (hUint.sub hint).congr (Eventually.of_forall fun t => by simp [smul_sub])
  have heq : ∫ t in Ioo 0 T, ψ t • (U t - g t) = (∫ t in Ioo 0 T, ψ t • U t) - ∫ t in Ioo 0 T, ψ t • g t := by
    simp_rw [smul_sub]; exact integral_sub hUint hgint
  have hL0 : 0 ≤ L := by linarith
  have hw0 : 0 < w := by linarith
  have hB : b - a ≤ B := by
    have hs : I ≤ Real.sqrt I := by nlinarith [Real.sq_sqrt hI.le, Real.sqrt_nonneg I]
    have h2 : 0 ≤ (M+Real.sqrt A)*I*P^2*L/w := by
      have := Real.sqrt_nonneg A
      have : 0 ≤ M + Real.sqrt A := by linarith
      positivity
    have h3 : Real.sqrt I ≤ P * Real.sqrt I := by nlinarith [Real.sqrt_nonneg I]
    show b - a ≤ P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
    linarith
  have hgb : ‖∫ t in Ioo 0 T, ψ t • g t‖ ≤ max K 0 * B := by
    have hR : 0 ≤ max K 0 := le_max_right _ _
    have hind : Integrable ((Icc a b).indicator (fun _ : ℝ => max K 0)) volume :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    have h1 : ‖∫ t in Ioo 0 T, ψ t • g t‖ ≤ ∫ t in Ioo 0 T, (Icc a b).indicator (fun _ : ℝ => max K 0) t := by
      apply norm_integral_le_of_norm_le hind.integrableOn
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
      by_cases hab' : t ∈ Icc a b
      · rw [indicator_of_mem hab', norm_smul]
        have := hψ1 t
        have := hg t ht
        have : ‖ψ t‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hψ1 t
        calc ‖ψ t‖ * ‖g t‖ ≤ 1 * max K 0 := by
              apply mul_le_mul this (le_trans (hg t ht) (le_max_left _ _)) (norm_nonneg _) zero_le_one
          _ = max K 0 := one_mul _
      · rw [indicator_of_notMem hab', (hψout t hab').1]; simp
    have h2 : ∫ t in Ioo 0 T, (Icc a b).indicator (fun _ : ℝ => max K 0) t ≤ ∫ t, (Icc a b).indicator (fun _ : ℝ => max K 0) t :=
      setIntegral_le_integral hind (Eventually.of_forall fun t => indicator_nonneg (fun _ _ => hR) t)
    have h3 : ∫ t, (Icc a b).indicator (fun _ : ℝ => max K 0) t = max K 0 * (b - a) := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp [Real.volume_real_Icc, hab, mul_comm]
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
      _ ≤ max K 0 * B := mul_le_mul_of_nonneg_left hB hR
  rw [heq]
  have hR : 0 ≤ max K 0 := le_max_right _ _
  have hBnn : 0 ≤ B := le_trans (by linarith) hB
  have hpi : 0 < 4 * Real.pi := by positivity
  have hc : ENNReal.ofReal (4*Real.pi)⁻¹ * ENNReal.ofReal (4*Real.pi*max K 0*B) = ENNReal.ofReal (max K 0 * B) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hwr : 0 ≤ w^(-1/2:ℝ) := Real.rpow_nonneg hw0.le _
  have hsplit : ENNReal.ofReal ((C₀ + 4*Real.pi*max K 0)*B) = ENNReal.ofReal (C₀*B) + ENNReal.ofReal (4*Real.pi*max K 0*B) := by
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmono : ENNReal.ofReal (C₀*w^(-1/2:ℝ)) ≤ ENNReal.ofReal ((C₀ + 4*Real.pi*max K 0)*w^(-1/2:ℝ)) := by
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ 4*Real.pi*max K 0 := by positivity
    nlinarith
  calc ENNReal.ofReal ‖(∫ t in Ioo 0 T, ψ t • U t) - ∫ t in Ioo 0 T, ψ t • g t‖
      ≤ ENNReal.ofReal (‖∫ t in Ioo 0 T, ψ t • U t‖ + max K 0 * B) :=
        ENNReal.ofReal_le_ofReal (norm_sub_le_of_le le_rfl hgb)
    _ = ENNReal.ofReal ‖∫ t in Ioo 0 T, ψ t • U t‖ + ENNReal.ofReal (max K 0 * B) :=
        ENNReal.ofReal_add (norm_nonneg _) (by positivity)
    _ ≤ ENNReal.ofReal (4*Real.pi)⁻¹ * (ENNReal.ofReal (C₀*B) + ENNReal.ofReal (C₀*w^(-1/2:ℝ)) * N)
        + ENNReal.ofReal (4*Real.pi)⁻¹ * ENNReal.ofReal (4*Real.pi*max K 0*B) := add_le_add key hc.ge
    _ = ENNReal.ofReal (4*Real.pi)⁻¹ * ((ENNReal.ofReal (C₀*B) + ENNReal.ofReal (4*Real.pi*max K 0*B))
        + ENNReal.ofReal (C₀*w^(-1/2:ℝ)) * N) := by ring
    _ ≤ _ := by
      rw [hsplit]
      gcongr

end
end OMAProof.ResonantCore


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

namespace OMA.VMH3

open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Metric
open scoped ContDiff NNReal Topology

/-- Relativistic velocity. -/
noncomputable def vel (p : Vec) : Vec := (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p

lemma norm_vel_le (p : Vec) : ‖vel p‖ ≤ 1 := by
  have hq : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : ‖p‖ ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [vel, norm_smul, norm_inv, Real.norm_of_nonneg hq.le, inv_mul_le_iff₀ hq, mul_one]
  exact hle

lemma contDiff_vel : ContDiff ℝ ∞ vel := by
  have h1 : ContDiff ℝ ∞ (fun p : Vec => Real.sqrt (1 + ‖p‖ ^ 2)) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) (fun p => by positivity)
  have h2 : ContDiff ℝ ∞ (fun p : Vec => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹) :=
    h1.inv (fun p => (Real.sqrt_pos.2 (by positivity)).ne')
  exact h2.smul contDiff_id

lemma cross_apply (a b : Vec) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  refine ⟨rfl, rfl, rfl⟩

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0, h1, h2]
  nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]

lemma contDiff_cross : ContDiff ℝ ∞ (fun z : Vec × Vec => cross z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro i; fin_cases i
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1); fun_prop
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2); fun_prop
  · change ContDiff ℝ ∞ (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0); fun_prop

/-- The characteristic vector field. -/
noncomputable def Psi (E B : Field) (k : ℝ) (t : ℝ) (z : Phase) : Phase :=
  (vel z.2, k • (E (t, z.1) + cross (vel z.2) (B (t, z.1))))

lemma norm_Psi_le (E B : Field) (k C : ℝ) (t : ℝ) (z : Phase)
    (hC : ‖E (t, z.1)‖ + ‖B (t, z.1)‖ ≤ C) : ‖Psi E B k t z‖ ≤ 1 + |k| * C := by
  have hv := norm_vel_le z.2
  have hF : ‖k • (E (t, z.1) + cross (vel z.2) (B (t, z.1)))‖ ≤ |k| * C := by
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
    calc ‖E (t, z.1) + cross (vel z.2) (B (t, z.1))‖
        ≤ ‖E (t, z.1)‖ + ‖cross (vel z.2) (B (t, z.1))‖ := norm_add_le _ _
      _ ≤ ‖E (t, z.1)‖ + ‖vel z.2‖ * ‖B (t, z.1)‖ := by gcongr; exact norm_cross_le _ _
      _ ≤ ‖E (t, z.1)‖ + 1 * ‖B (t, z.1)‖ := by gcongr
      _ ≤ C := by linarith
  have h0 : 0 ≤ |k| * C := (norm_nonneg _).trans hF
  rw [Psi, Prod.norm_def]
  exact max_le (by linarith) (by linarith)

lemma contDiffOn_Psi (E B : Field) (k T : ℝ)
    (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Phase => Psi E B k w.1 w.2) {w | w.1 ∈ Icc 0 T} := by
  have hproj : ContDiff ℝ ∞ (fun w : ℝ × Phase => (w.1, w.2.1)) := by fun_prop
  have hmaps : MapsTo (fun w : ℝ × Phase => (w.1, w.2.1)) {w | w.1 ∈ Icc 0 T} (fieldSlab T) :=
    fun w hw => hw
  have hE' := hE.comp hproj.contDiffOn hmaps
  have hB' := hB.comp hproj.contDiffOn hmaps
  have hv : ContDiff ℝ ∞ (fun w : ℝ × Phase => vel w.2.2) := contDiff_vel.comp (by fun_prop)
  unfold Psi
  apply ContDiffOn.prodMk hv.contDiffOn
  apply ContDiffOn.const_smul
  apply hE'.add
  exact contDiff_cross.comp_contDiffOn (hv.contDiffOn.prodMk hB')


lemma Icc_mem_nhdsGE' {T t : ℝ} (ht : t ∈ Ico 0 T) : Icc 0 T ∈ 𝓝[≥] t :=
  mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun x hx => ⟨ht.1.trans hx.2, hx.1.le⟩⟩

section flow

variable (E B : Field) (k T C : ℝ)

/-- A solution of the characteristic system on `[0, T]`. -/
def IsSol (γ : ℝ → Phase) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (Psi E B k t (γ t)) (Icc 0 T) t

variable {E B k T C}

lemma lip_Psi (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (R : ℝ) : ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (Psi E B k t) (closedBall (0 : Phase) R) := by
  have hsub : Icc 0 T ×ˢ closedBall (0 : Phase) R ⊆ {w : ℝ × Phase | w.1 ∈ Icc 0 T} :=
    fun w hw => hw.1
  obtain ⟨K, hK⟩ := ((contDiffOn_Psi E B k T hE hB).mono hsub).exists_lipschitzOnWith
    (by simp) ((convex_Icc 0 T).prod (convex_closedBall 0 R))
    (isCompact_Icc.prod (isCompact_closedBall 0 R))
  refine ⟨K, fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have := hK.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  simpa [Prod.dist_eq] using this

lemma contOn_Psi (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (z : Phase) : ContinuousOn (fun t => Psi E B k t z) (Icc 0 T) :=
  (contDiffOn_Psi E B k T hE hB).continuousOn.comp (f := fun t : ℝ => (t, z))
    (by fun_prop : Continuous fun t : ℝ => (t, z)).continuousOn (fun t ht => ht)


lemma sol_dev (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    {γ : ℝ → Phase} (hγ : IsSol E B k T γ) :
    ∀ t ∈ Icc 0 T, ‖γ t - γ 0‖ ≤ (1 + |k| * C) * t := by
  intro t ht
  have := norm_image_sub_le_of_norm_deriv_le_segment' hγ
    (fun s hs => norm_Psi_le E B k C s _ (hC s (Ico_subset_Icc_self hs) _)) t ht
  simpa using this

lemma sol_unique (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    {γ₁ γ₂ : ℝ → Phase} (h₁ : IsSol E B k T γ₁) (h₂ : IsSol E B k T γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  set R := ‖γ₁ 0‖ + (1 + |k| * C) * T
  obtain ⟨K, hK⟩ := lip_Psi (k := k) hE hB R
  have mem : ∀ γ : ℝ → Phase, IsSol E B k T γ → γ 0 = γ₁ 0 →
      ∀ t ∈ Ico 0 T, γ t ∈ closedBall (0 : Phase) R := by
    intro γ hγ hγ0 t ht
    have hd := sol_dev hC hγ t (Ico_subset_Icc_self ht)
    rw [hγ0] at hd
    have hC0 : 0 ≤ 1 + |k| * C := by
      have := norm_Psi_le E B k C 0 0 (hC 0 ⟨le_rfl, ht.1.trans ht.2.le⟩ _)
      exact (norm_nonneg _).trans this
    rw [mem_closedBall, dist_zero_right]
    calc ‖γ t‖ = ‖(γ t - γ₁ 0) + γ₁ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖γ t - γ₁ 0‖ + ‖γ₁ 0‖ := norm_add_le _ _
      _ ≤ (1 + |k| * C) * t + ‖γ₁ 0‖ := by linarith
      _ ≤ R := by
          have : (1 + |k| * C) * t ≤ (1 + |k| * C) * T :=
            mul_le_mul_of_nonneg_left ht.2.le hC0
          linarith
  have deriv : ∀ γ : ℝ → Phase, IsSol E B k T γ →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt γ (Psi E B k t (γ t)) (Ici t) t :=
    fun γ hγ t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE' ht)
  have cont : ∀ γ : ℝ → Phase, IsSol E B k T γ → ContinuousOn γ (Icc 0 T) :=
    fun γ hγ t ht => (hγ t ht).continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0 : Phase) R)
    (fun t ht => hK t (Ico_subset_Icc_self ht)) (cont γ₁ h₁) (deriv γ₁ h₁) (mem γ₁ h₁ rfl)
    (cont γ₂ h₂) (deriv γ₂ h₂) (mem γ₂ h₂ h0.symm) h0


lemma C_nonneg (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) : 0 ≤ C :=
  le_trans (by positivity) (hC 0 ⟨le_rfl, hT.le⟩ 0)

lemma isPL (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (t₁ : Icc (0 : ℝ) T) (w : Phase) :
    ∃ K : ℝ≥0, IsPicardLindelof (Psi E B k) t₁ w
      (Real.toNNReal ((1 + |k| * C) * T + 1)) 1 (Real.toNNReal (1 + |k| * C)) K := by
  have hC0 := C_nonneg hC hT
  obtain ⟨K, hK⟩ := lip_Psi (k := k) hE hB (‖w‖ + ((1 + |k| * C) * T + 1))
  refine ⟨K, ⟨fun t ht => (hK t ht).mono ?_, fun x _ => contOn_Psi hE hB x,
    fun t ht x _ => (norm_Psi_le E B k C t x (hC t ht _)).trans (Real.le_coe_toNNReal _), ?_⟩⟩
  · apply closedBall_subset_closedBall'
    rw [dist_zero_right, Real.coe_toNNReal _ (by positivity)]
    linarith
  · rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
    have h1 : max (T - t₁) (t₁ - 0) ≤ T := max_le (by linarith [t₁.2.1]) (by linarith [t₁.2.2])
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + |k| * C by positivity)
    linarith

lemma exists_sol (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (t₁ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (w : Phase) :
    ∃ γ : ℝ → Phase, γ t₁ = w ∧ IsSol E B k T γ := by
  obtain ⟨K, hK⟩ := isPL hC hT hE hB ⟨t₁, ht₁⟩ w
  exact hK.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self zero_le_one)

lemma local_flow (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T))
    (hB : ContDiffOn ℝ ∞ B (fieldSlab T)) (z₀ : Phase) :
    ∃ β : Phase × ℝ → Phase, (∀ x ∈ closedBall z₀ 1, β (x, 0) = x ∧
      IsSol E B k T (fun t => β (x, t))) ∧ ContinuousOn β (closedBall z₀ 1 ×ˢ Icc 0 T) := by
  obtain ⟨K, hK⟩ := isPL hC hT hE hB ⟨0, le_rfl, hT.le⟩ z₀
  obtain ⟨β, hβ, hcont⟩ := hK.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨β, fun x hx => ⟨(hβ x (by simpa using hx)).1, (hβ x (by simpa using hx)).2⟩, ?_⟩
  simpa using hcont


lemma norm_Psi_snd_le (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C)
    (t : ℝ) (z : Phase) (ht : t ∈ Icc 0 T) :
    ‖(Psi E B k t z).2‖ ≤ |k| * C := by
  have hv := norm_vel_le z.2
  have hCt := hC t ht z.1
  show ‖k • (E (t, z.1) + cross (vel z.2) (B (t, z.1)))‖ ≤ |k| * C
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg k)
  calc ‖E (t, z.1) + cross (vel z.2) (B (t, z.1))‖
      ≤ ‖E (t, z.1)‖ + ‖cross (vel z.2) (B (t, z.1))‖ := norm_add_le _ _
    _ ≤ ‖E (t, z.1)‖ + ‖vel z.2‖ * ‖B (t, z.1)‖ := by gcongr; exact norm_cross_le _ _
    _ ≤ ‖E (t, z.1)‖ + 1 * ‖B (t, z.1)‖ := by gcongr
    _ ≤ C := by linarith


lemma flow_cont (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    : Continuous (fun w : ℝ × Phase => γ w.2 (projIcc 0 T hT.le w.1)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  obtain ⟨β, hβ, hcont⟩ := local_flow hC hT hE hB (k := k) z₀
  set g : ℝ × Phase → Phase × ℝ := fun w => (w.2, (projIcc 0 T hT.le w.1 : ℝ))
  have hg : Continuous g := by
    have : Continuous fun w : ℝ × Phase => (projIcc 0 T hT.le w.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    exact continuous_snd.prodMk this
  set U : Set (ℝ × Phase) := univ ×ˢ ball z₀ 1
  have hU : U ∈ 𝓝 (t₀, z₀) := prod_mem_nhds Filter.univ_mem (ball_mem_nhds z₀ one_pos)
  have hmaps : MapsTo g U (closedBall z₀ 1 ×ˢ Icc 0 T) :=
    fun w hw => ⟨ball_subset_closedBall hw.2, (projIcc 0 T hT.le w.1).2⟩
  have hcomp : ContinuousAt (β ∘ g) (t₀, z₀) :=
    ((hcont.continuousWithinAt (hmaps (mem_of_mem_nhds hU))).comp hg.continuousAt.continuousWithinAt
      hmaps).continuousAt hU
  apply hcomp.congr
  filter_upwards [hU] with w hw
  have heq := sol_unique hC hE hB (hβ w.2 (ball_subset_closedBall hw.2)).2 (hγs w.2)
    (by rw [(hβ w.2 (ball_subset_closedBall hw.2)).1, hγ0])
  exact heq (projIcc 0 T hT.le w.1).2

lemma flow_surj (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Function.Surjective (fun z => γ z (projIcc 0 T hT.le t)) := by
  intro w
  obtain ⟨δ, hδt, hδ⟩ := exists_sol hC hT hE hB (k := k) t ht w
  refine ⟨δ 0, ?_⟩
  have := sol_unique hC hE hB (hγs (δ 0)) hδ (hγ0 _) ht
  simp only [projIcc_of_mem hT.le ht]
  rw [this, hδt]

lemma flow_deriv (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (z : Phase) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => γ z (projIcc 0 T hT.le s))
      (Psi E B k t (γ z (projIcc 0 T hT.le t))) (Icc 0 T) t := by
  rw [projIcc_of_mem hT.le ht]
  exact (hγs z t ht).congr_of_mem (fun s hs => by rw [projIcc_of_mem hT.le hs]) ht

lemma flow_mom (hC : ∀ t ∈ Icc 0 T, ∀ x, ‖E (t, x)‖ + ‖B (t, x)‖ ≤ C) (hT : 0 < T) (hE : ContDiffOn ℝ ∞ E (fieldSlab T)) (hB : ContDiffOn ℝ ∞ B (fieldSlab T))
    (γ : Phase → ℝ → Phase) (hγ0 : ∀ z, γ z 0 = z) (hγs : ∀ z, IsSol E B k T (γ z))
    (z : Phase) (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
    ‖(γ z b).2 - (γ z a).2‖ ≤ |k| * C * (b - a) := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt (fun s => (γ z s).2) (Psi E B k s (γ z s)).2
      (Icc a b) s := by
    intro s hs
    have h1 := ((hγs z s (hsub hs)).mono hsub)
    exact (ContinuousLinearMap.snd ℝ Vec Vec).hasFDerivAt.comp_hasDerivWithinAt s h1
  exact norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun s hs => norm_Psi_snd_le hC s _ (hsub (Ico_subset_Icc_self hs))) b ⟨hab, le_rfl⟩

end flow

lemma decomp (D : ℝ × Phase →L[ℝ] ℝ) (u w : Vec) :
    D (1, (u, w)) = D (1, (0, 0)) + (∑ j, u j * D (0, (basis j, 0))) +
      (∑ j, w j * D (0, (0, basis j))) := by
  have key : ((1 : ℝ), (u, w)) = (1, (0, 0)) +
      (u 0 • ((0 : ℝ), (basis 0, (0 : Vec))) + u 1 • ((0 : ℝ), (basis 1, (0 : Vec))) +
        u 2 • ((0 : ℝ), (basis 2, (0 : Vec)))) +
      (w 0 • ((0 : ℝ), ((0 : Vec), basis 0)) + w 1 • ((0 : ℝ), ((0 : Vec), basis 1)) +
        w 2 • ((0 : ℝ), ((0 : Vec), basis 2))) := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [basis]
    · ext i; fin_cases i <;> simp [basis]
  rw [key]
  simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_three]

lemma partial_x (f : ℝ × Phase → ℝ) (s : ℝ) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) (j : Fin 3) :
    partialDeriv (fun y => f (s, y, p)) x j = D (0, (basis j, 0)) := by
  have hin : HasFDerivAt (fun y : Vec => ((s, (y, p)) : ℝ × Phase))
      ((0 : Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x :=
    (hasFDerivAt_const s x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const p x))
  have := (hD.comp x hin).fderiv
  unfold partialDeriv
  rw [show (fun y => f (s, y, p)) = f ∘ (fun y : Vec => ((s, (y, p)) : ℝ × Phase)) from rfl,
    this]
  simp

lemma partial_p (f : ℝ × Phase → ℝ) (s : ℝ) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) (j : Fin 3) :
    partialDeriv (fun w => f (s, x, w)) p j = D (0, (0, basis j)) := by
  have hin : HasFDerivAt (fun w : Vec => ((s, (x, w)) : ℝ × Phase))
      ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) p :=
    (hasFDerivAt_const s p).prodMk ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))
  have := (hD.comp p hin).fderiv
  unfold partialDeriv
  rw [show (fun w => f (s, x, w)) = f ∘ (fun w : Vec => ((s, (x, w)) : ℝ × Phase)) from rfl,
    this]
  simp

lemma partial_t (f : ℝ × Phase → ℝ) (s : ℝ) (hs : 0 < s) (x p : Vec) (D : ℝ × Phase →L[ℝ] ℝ)
    (hD : HasFDerivAt f D (s, (x, p))) :
    derivWithin (fun r => f (r, x, p)) (Ici 0) s = D (1, (0, 0)) := by
  have hin : HasDerivAt (fun r : ℝ => ((r, (x, p)) : ℝ × Phase)) ((1 : ℝ), ((0 : Vec), (0 : Vec))) s :=
    (hasDerivAt_id s).prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_const s p))
  have := hD.comp_hasDerivAt s hin
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
  exact this.deriv

section cons

variable {E B : Field} {k T : ℝ}

lemma conserve (f : ℝ × Phase → ℝ) (hf : ContDiffOn ℝ ∞ f (densitySlab T))
    (hpde : ∀ t ∈ Ico 0 T, ∀ x p, derivWithin (fun r => f (r, x, p)) (Ici 0) t +
      (∑ j, vel p j * partialDeriv (fun y => f (t, y, p)) x j) +
      (∑ j, (Psi E B k t (x, p)).2 j * partialDeriv (fun w => f (t, x, w)) p j) = 0)
    (δ : ℝ → Phase) (hδ : IsSol E B k T δ) : ∀ t ∈ Icc 0 T, f (t, δ t) = f (0, δ 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · rw [← h0]
  have hδc : ContinuousOn δ (Icc 0 T) := fun s hs => (hδ s hs).continuousWithinAt
  have hcont : ContinuousOn (fun s => f (s, δ s)) (Icc 0 t) := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    exact hf.continuousOn.comp (continuousOn_id.prodMk (hδc.mono hsub)) (fun s hs => hsub hs)
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => f (s, δ s)) 0 s := by
    intro s hs
    have hsT : s < T := lt_of_lt_of_le hs.2 ht.2
    have hmem : densitySlab T ∈ 𝓝 (s, δ s) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds hs.1 hsT)
    have hfd : HasFDerivAt f (fderiv ℝ f (s, δ s)) (s, δ s) :=
      ((hf.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt
    have hδd : HasDerivAt δ (Psi E B k s (δ s)) s :=
      (hδ s ⟨hs.1.le, hsT.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hsT)
    have hcomp := hfd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hδd)
    set D := fderiv ℝ f (s, δ s)
    have hD : HasFDerivAt f D (s, ((δ s).1, (δ s).2)) := hfd
    have hp := hpde s ⟨hs.1.le, hsT⟩ (δ s).1 (δ s).2
    rw [partial_t f s hs.1 _ _ D hD] at hp
    simp only [partial_x f s _ _ D hD, partial_p f s _ _ D hD] at hp
    have h0 : D ((1 : ℝ), Psi E B k s (δ s)) = 0 := by
      have : Psi E B k s (δ s) = (vel (δ s).2, (Psi E B k s ((δ s).1, (δ s).2)).2) := rfl
      rw [this, decomp]
      exact hp
    rw [h0] at hcomp
    exact hcomp
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun s => f (s, δ s)) (fun _ => 0) htpos hcont
    hderiv
  have : f (t, δ t) - f (0, δ 0) = 0 := by
    have hne : t - 0 ≠ 0 := by linarith
    field_simp at heq
    linarith
  linarith

end cons

end OMA.VMH3

open OMA.VMH3 in
theorem leaf_main :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro E B f k T hT J q v F hf hE hB hpde hCex
  obtain ⟨C, hC⟩ := hCex
  choose γ hγ0 hγs using fun z => exists_sol hC hT hE hB (k := k) 0 ⟨le_rfl, hT.le⟩ z
  have hG : ∀ z, ∀ t ∈ Set.Icc 0 T, γ z (Set.projIcc 0 T hT.le t) = γ z t := fun z t ht => by
    rw [Set.projIcc_of_mem hT.le ht]
  refine ⟨fun z t => γ z (Set.projIcc 0 T hT.le t), flow_cont hC hT hE hB γ hγ0 hγs,
    fun z => ?_, fun t ht => flow_surj hC hT hE hB γ hγ0 hγs t ht, fun z t ht => ?_,
    fun z t ht => flow_deriv hC hT hE hB γ hγ0 hγs z t ht, |k| * C,
    mul_nonneg (abs_nonneg k) (C_nonneg hC hT), fun z a ha b hb => ?_⟩
  · simp only
    rw [hG z 0 ⟨le_rfl, hT.le⟩, hγ0]
  · simp only
    rw [hG z t ht, conserve f hf hpde (γ z) (hγs z) t ht, hγ0]
  · simp only
    rw [hG z a ha, hG z b hb]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)]
      exact flow_mom hC hT hE hB γ hγ0 hγs z a b ha hb hab
    · rw [abs_of_nonpos (show b - a ≤ 0 by linarith), norm_sub_rev]
      have := flow_mom hC hT hE hB γ hγ0 hγs z b a hb ha hba
      linarith

end OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

namespace OMA.VMRamp

open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter

/-- The trapezoidal ramp on `[a, b]` with slopes `1 / δ`. -/
noncomputable def ramp (a b δ : ℝ) (t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - a) / δ) ((b - t) / δ)))

lemma ramp_lip (a b δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (ramp a b δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h1 : |(s - a) / δ - (t - a) / δ| = (1 / δ) * |s - t| := by
    rw [← sub_div, show s - a - (t - a) = s - t by ring, abs_div, abs_of_pos hδ]; ring
  have h2 : |(b - s) / δ - (b - t) / δ| = (1 / δ) * |s - t| := by
    rw [← sub_div, show b - s - (b - t) = -(s - t) by ring, abs_div, abs_neg, abs_of_pos hδ]; ring
  have hmin := abs_min_sub_min_le_max ((s - a) / δ) ((b - s) / δ) ((t - a) / δ) ((b - t) / δ)
  have hmax := abs_max_sub_max_le_abs (min ((s - a) / δ) ((b - s) / δ))
    (min ((t - a) / δ) ((b - t) / δ)) 0
  have hm1 := abs_min_sub_min_le_max (1 : ℝ) (max (min ((s - a) / δ) ((b - s) / δ)) 0)
    1 (max (min ((t - a) / δ) ((b - t) / δ)) 0)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [ramp]
  rw [max_comm 0 (min ((s - a) / δ) ((b - s) / δ)), max_comm 0 (min ((t - a) / δ) ((b - t) / δ))]
  rw [h1, h2, max_self] at hmin
  simp only [sub_self, abs_zero] at hm1
  calc _ ≤ max 0 |max (min ((s - a) / δ) ((b - s) / δ)) 0 - max (min ((t - a) / δ) ((b - t) / δ)) 0| := hm1
    _ ≤ (1 / δ) * |s - t| := max_le (by positivity) (hmax.trans hmin)

lemma ramp_eq_zero_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : ramp a b δ t = 0 := by
  have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [ramp]
  rw [max_eq_left ((min_le_left _ _).trans this), min_eq_right (by norm_num)]

lemma ramp_eq_zero_right {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) : ramp a b δ t = 0 := by
  have : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [ramp]
  rw [max_eq_left ((min_le_right _ _).trans this), min_eq_right (by norm_num)]

lemma ramp_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) :
    ramp a b δ t = 1 := by
  have e1 : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have e2 : 1 ≤ (b - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  simp only [ramp]
  exact min_eq_left ((le_min e1 e2).trans (le_max_right _ _))

lemma ramp_eq_up {a b δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) (h0 : a ≤ t)
    (h1 : t ≤ a + δ) : ramp a b δ t = (t - a) / δ := by
  have e0 : 0 ≤ (t - a) / δ := div_nonneg (by linarith) hδ.le
  have e1 : (t - a) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have e2 : (t - a) / δ ≤ (b - t) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  simp only [ramp]
  rw [min_eq_left e2, max_eq_right e0, min_eq_right e1]

lemma ramp_eq_down {a b δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) (h0 : b - δ ≤ t)
    (h1 : t ≤ b) : ramp a b δ t = (b - t) / δ := by
  have e0 : 0 ≤ (b - t) / δ := div_nonneg (by linarith) hδ.le
  have e1 : (b - t) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have e2 : (b - t) / δ ≤ (t - a) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  simp only [ramp]
  rw [min_eq_right e2, max_eq_right e0, min_eq_right e1]


lemma int_up (V F : ℝ → Vec) (a δ : ℝ) (hδ : 0 < δ) (hVc : ContinuousOn V (Icc a (a + δ)))
    (hFc : ContinuousOn F (Icc a (a + δ))) (hD : ∀ t ∈ Ioo a (a + δ), HasDerivAt V (F t) t) :
    ∫ t in a..a + δ, ((t - a) / δ) • F t = V (a + δ) - (1 / δ) • ∫ t in a..a + δ, V t := by
  have hle : a ≤ a + δ := by linarith
  have hc : Continuous fun t : ℝ => (t - a) / δ := by fun_prop
  have hderiv : ∀ t ∈ Ioo a (a + δ), HasDerivAt (fun t => ((t - a) / δ) • V t)
      (((t - a) / δ) • F t + (1 / δ) • V t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t - a) / δ) (1 / δ) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const δ
    exact h1.smul (hD t ht)
  have hint1 : IntervalIntegrable (fun t => ((t - a) / δ) • F t) volume a (a + δ) :=
    (hc.continuousOn.smul hFc).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t => (1 / δ) • V t) volume a (a + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hle (show ContinuousOn (fun t => (1 / δ) • V t) _ from hVc.const_smul (1 / δ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => ((t - a) / δ) • V t) hle (hc.continuousOn.smul hVc) hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_smul] at hftc
  have e1 : (a + δ - a) / δ = 1 := by field_simp; ring
  simp only [e1, sub_self, zero_div, one_smul, zero_smul, sub_zero] at hftc
  linear_combination (norm := module) hftc

lemma int_down (V F : ℝ → Vec) (b δ : ℝ) (hδ : 0 < δ) (hVc : ContinuousOn V (Icc (b - δ) b))
    (hFc : ContinuousOn F (Icc (b - δ) b)) (hD : ∀ t ∈ Ioo (b - δ) b, HasDerivAt V (F t) t) :
    ∫ t in b - δ..b, ((b - t) / δ) • F t = (1 / δ) • (∫ t in b - δ..b, V t) - V (b - δ) := by
  have hle : b - δ ≤ b := by linarith
  have hc : Continuous fun t : ℝ => (b - t) / δ := by fun_prop
  have hderiv : ∀ t ∈ Ioo (b - δ) b, HasDerivAt (fun t => ((b - t) / δ) • V t)
      (((b - t) / δ) • F t + (-(1 / δ)) • V t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (b - t) / δ) (-(1 / δ)) t := by
      have := ((hasDerivAt_id t).const_sub b).div_const δ
      simpa [neg_div] using this
    exact h1.smul (hD t ht)
  have hint1 : IntervalIntegrable (fun t => ((b - t) / δ) • F t) volume (b - δ) b :=
    (hc.continuousOn.smul hFc).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t => (-(1 / δ)) • V t) volume (b - δ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hle (show ContinuousOn (fun t => (-(1 / δ)) • V t) _ from hVc.const_smul (-(1 / δ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => ((b - t) / δ) • V t) hle (hc.continuousOn.smul hVc) hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_smul] at hftc
  have e1 : (b - (b - δ)) / δ = 1 := by field_simp; ring
  simp only [e1, sub_self, zero_div, one_smul, zero_smul, zero_sub, neg_smul] at hftc
  linear_combination (norm := module) hftc

lemma ramp_integral (V F : ℝ → Vec) (T a b δ : ℝ) (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a)
    (ha : 0 ≤ a) (hbT : b ≤ T) (hVc : ContinuousOn V (Icc 0 T)) (hFc : ContinuousOn F (Icc 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt V (F t) t) :
    ∫ t in Ioo 0 T, ramp a b δ t • F t =
      (1 / δ) • (∫ t in b - δ..b, V t) - (1 / δ) • ∫ t in a..a + δ, V t := by
  have hT : 0 ≤ T := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  have hg : ContinuousOn (fun t => ramp a b δ t • F t) (Icc 0 T) :=
    (ramp_lip a b δ hδ).continuous.continuousOn.smul hFc
  have hii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T →
      IntervalIntegrable (fun t => ramp a b δ t • F t) volume x y := fun x y hx hxy hyT =>
    (hg.mono (Icc_subset_Icc hx hyT)).intervalIntegrable_of_Icc hxy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a le_rfl ha (by linarith))
      (hii a T ha (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hii a (a + δ) ha (by linarith) (by linarith))
      (hii (a + δ) T (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hii (a + δ) (b - δ) (by linarith) (by linarith) (by linarith))
      (hii (b - δ) T (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hii (b - δ) b (by linarith) (by linarith) hbT) (hii b T (by linarith) hbT le_rfl)]
  have p1 : ∫ t in (0 : ℝ)..a, ramp a b δ t • F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec))]
    · simp
    intro t ht
    rw [uIcc_of_le ha] at ht
    simp [ramp_eq_zero_left hδ ht.2]
  have p5 : ∫ t in b..T, ramp a b δ t • F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec))]
    · simp
    intro t ht
    rw [uIcc_of_le hbT] at ht
    simp [ramp_eq_zero_right hδ ht.1]
  have p3 : ∫ t in a + δ..b - δ, ramp a b δ t • F t = V (b - δ) - V (a + δ) := by
    rw [intervalIntegral.integral_congr (g := F)]
    · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (hVc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      · intro t ht
        exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact (hFc.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
          (by linarith)
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp [ramp_eq_one hδ ht.1 ht.2]
  have p2 : ∫ t in a..a + δ, ramp a b δ t • F t = V (a + δ) - (1 / δ) • ∫ t in a..a + δ, V t := by
    rw [intervalIntegral.integral_congr (g := fun t => ((t - a) / δ) • F t)]
    · apply int_up V F a δ hδ (hVc.mono (Icc_subset_Icc ha (by linarith)))
        (hFc.mono (Icc_subset_Icc ha (by linarith)))
      intro t ht
      exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp only [ramp_eq_up hδ h2δ ht.1 ht.2]
  have p4 : ∫ t in b - δ..b, ramp a b δ t • F t = (1 / δ) • (∫ t in b - δ..b, V t) - V (b - δ) := by
    rw [intervalIntegral.integral_congr (g := fun t => ((b - t) / δ) • F t)]
    · apply int_down V F b δ hδ (hVc.mono (Icc_subset_Icc (by linarith) hbT))
        (hFc.mono (Icc_subset_Icc (by linarith) hbT))
      intro t ht
      exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp only [ramp_eq_down hδ h2δ ht.1 ht.2]
  rw [p1, p2, p3, p4, p5]
  abel

lemma avg_err (V : ℝ → Vec) (x y δ K : ℝ) (hδ : 0 < δ) (hxy : y = x + δ)
    (hVc : ContinuousOn V (Icc x y)) (c : Vec)
    (hK : ∀ t ∈ Ioc x y, ‖c - V t‖ ≤ K) :
    ‖c - (1 / δ) • ∫ t in x..y, V t‖ ≤ K := by
  have hle : x ≤ y := by linarith
  have hint : IntervalIntegrable V volume x y := hVc.intervalIntegrable_of_Icc hle
  have e : c - (1 / δ) • ∫ t in x..y, V t = (1 / δ) • ∫ t in x..y, (c - V t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_sub, smul_smul, hxy]
    have : 1 / δ * (x + δ - x) = 1 := by field_simp; ring
    rw [this, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := fun t => c - V t) (C := K) (fun t ht => by
      rw [uIoc_of_le hle] at ht
      exact hK t ht)
  rw [hxy, show |x + δ - x| = δ by rw [show x + δ - x = δ by ring, abs_of_pos hδ]] at hb
  calc 1 / δ * ‖∫ t in x..y, (c - V t)‖ ≤ 1 / δ * (K * δ) := by
        rw [hxy]; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K := by field_simp

set_option maxHeartbeats 1000000 in
theorem solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro V F T C M A P L q B hC hM hA hCM hCMA hCA hP hL hVc hFc hD hboot n a b w I ha hab hbT
    hqa hqr hmain
  have hq1 : ∀ t, 1 ≤ q t := fun t => by
    show 1 ≤ Real.sqrt (1 + ‖V t‖ ^ 2)
    have := Real.abs_le_sqrt (x := 1) (y := 1 + ‖V t‖ ^ 2) (by nlinarith [norm_nonneg (V t)])
    rwa [abs_one] at this
  have hVq : ∀ t, ‖V t‖ ≤ q t := fun t => by
    show ‖V t‖ ≤ Real.sqrt (1 + ‖V t‖ ^ 2)
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  have hw : 0 < w := by positivity
  have hqa' := hqr a ⟨le_rfl, hab⟩
  have hqb' := hqr b ⟨hab, le_rfl⟩
  have hwP : 128 * w ≤ P := by linarith [hqa'.1]
  have hP0 : 0 < P := by linarith
  have hVb : ‖V b‖ ≤ 8 * w := (hVq b).trans hqb'.2
  have hVa : ‖V a‖ ≤ 8 * w := (hVq a).trans hqa'.2
  have hΔ : ‖V b - V a‖ ≤ 16 * w := (norm_sub_le _ _).trans (by linarith)
  have hI0 : 0 ≤ I := by simp only [I]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hPLw : 0 ≤ P ^ 2 * L / w := by positivity
  have hX : 0 ≤ M * P * Real.sqrt I := by positivity
  have hY : 0 ≤ A * I * (P ^ 2 * L / w) := by positivity
  show ‖V b - V a‖ ≤ (M * P * Real.sqrt I + A * I * (P ^ 2 * L / w)) / 2
  by_cases hsm : 0 < I ∧ I ≤ 1 ∧ I ≤ (w / P) ^ 2
  · obtain ⟨hIpos, hI1, hIw⟩ := hsm
    set δ := I / 256 with hδdef
    have hδ : 0 < δ := by positivity
    have hIba : I = b - a := rfl
    have h2δ : 2 * δ ≤ b - a := by rw [← hIba]; linarith
    set ψ := VMRamp.ramp a b δ with hψ
    have hlip := VMRamp.ramp_lip a b δ hδ
    have hψb : ∀ t, |ψ t| ≤ 1 := fun t => by
      simp only [ψ, VMRamp.ramp]
      rw [abs_le]
      exact ⟨by linarith [le_min (show (0:ℝ) ≤ 1 by norm_num) (le_max_left 0 (min ((t - a) / δ) ((b - t) / δ)))],
        min_le_left _ _⟩
    have hout : ∀ t ∉ Icc a b, ψ t = 0 ∧ deriv ψ t = 0 := by
      intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · refine ⟨VMRamp.ramp_eq_zero_left hδ ht.le, ?_⟩
        have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht] with s hs
          exact VMRamp.ramp_eq_zero_left hδ (le_of_lt hs)
        rw [hev.deriv_eq]; simp
      · refine ⟨VMRamp.ramp_eq_zero_right hδ ht.le, ?_⟩
        have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          exact VMRamp.ramp_eq_zero_right hδ (le_of_lt hs)
        rw [hev.deriv_eq]; simp
    have hder : ∀ t ∈ Icc a b, |deriv ψ t| ≤ 512 / I := by
      intro t _
      have := norm_deriv_le_of_lipschitz (x₀ := t) hlip
      rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at this
      refine this.trans ?_
      rw [hδdef, div_div_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by norm_num) hIpos.le
    have hψT : ψ T = 0 := VMRamp.ramp_eq_zero_right hδ hbT
    have hint := hmain hIpos hI1 hIw (by linarith) ψ ⟨_, hlip⟩ hψb hout hder hψT
    rw [VMRamp.ramp_integral V F T a b δ hδ h2δ ha hbT hVc hFc hD] at hint
    -- bootstrap on short subintervals
    set Bδ := M * P * Real.sqrt δ + A * δ * (P ^ 2 * L / w) with hBδ
    have hmonoB : ∀ J, 0 ≤ J → J ≤ δ → M * P * Real.sqrt J + A * J * (P ^ 2 * L / w) ≤ Bδ := by
      intro J hJ0 hJ
      have h1 : M * P * Real.sqrt J ≤ M * P * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) (by positivity)
      have h2 : A * J * (P ^ 2 * L / w) ≤ A * δ * (P ^ 2 * L / w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by linarith)) hPLw
      linarith
    have hEb : ‖V b - (1 / δ) • ∫ t in b - δ..b, V t‖ ≤ Bδ := by
      apply VMRamp.avg_err V (b - δ) b δ Bδ hδ (by ring)
        (hVc.mono (Icc_subset_Icc (by linarith) hbT))
      intro t ht
      have hb := hboot n t b (by linarith [ht.1]) ht.2 hbT
        (fun s hs => hqr s ⟨by linarith [ht.1, hs.1], hs.2⟩)
      exact hb.trans (hmonoB (b - t) (by linarith [ht.2]) (by linarith [ht.1]))
    have hEa : ‖V a - (1 / δ) • ∫ t in a..a + δ, V t‖ ≤ Bδ := by
      apply VMRamp.avg_err V a (a + δ) δ Bδ hδ rfl
        (hVc.mono (Icc_subset_Icc ha (by linarith)))
      intro t ht
      have hb := hboot n a t ha (by linarith [ht.1]) (by linarith [ht.2])
        (fun s hs => hqr s ⟨hs.1, by linarith [ht.2, hs.2]⟩)
      rw [norm_sub_rev]
      exact hb.trans (hmonoB (t - a) (by linarith [ht.1]) (by linarith [ht.2]))
    have hsplit : V b - V a = (V b - (1 / δ) • ∫ t in b - δ..b, V t)
        - (V a - (1 / δ) • ∫ t in a..a + δ, V t)
        + ((1 / δ) • (∫ t in b - δ..b, V t) - (1 / δ) • ∫ t in a..a + δ, V t) := by abel
    have hnorm : ‖V b - V a‖ ≤ 2 * Bδ +
        C * (P * Real.sqrt I + (M + Real.sqrt A) * I * P ^ 2 * L / w) := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (V b - (1 / δ) • ∫ t in b - δ..b, V t)
        (V a - (1 / δ) • ∫ t in a..a + δ, V t)
      linarith
    have hsq : Real.sqrt δ = Real.sqrt I / 16 := by
      rw [hδdef, show I / 256 = (1 / 16) ^ 2 * I by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
      ring
    have hsA : 16 * C ≤ Real.sqrt A :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
    have hA0 : 0 ≤ A := by linarith
    have hCsA : C * Real.sqrt A ≤ A / 16 := by
      have := Real.mul_self_sqrt hA0
      nlinarith [Real.sqrt_nonneg A]
    set Xv := P * Real.sqrt I with hXv
    set Yv := I * (P ^ 2 * L / w) with hYv
    have hX0 : 0 ≤ Xv := by positivity
    have hY0 : 0 ≤ Yv := by positivity
    have e1 : (M + Real.sqrt A) * I * P ^ 2 * L / w = (M + Real.sqrt A) * Yv := by
      rw [hYv]; ring
    have hCX : C * Xv ≤ M / 8 * Xv := mul_le_mul_of_nonneg_right (by linarith) hX0
    have hCMY : C * M * Yv ≤ A / 16 * Yv := mul_le_mul_of_nonneg_right (by linarith) hY0
    have hCAY : C * Real.sqrt A * Yv ≤ A / 16 * Yv := mul_le_mul_of_nonneg_right hCsA hY0
    have hBδ' : Bδ = M * Xv / 16 + A * Yv / 256 := by
      rw [hBδ, hsq, hXv, hYv, hδdef]; ring
    rw [e1, hBδ'] at hnorm
    have goal_eq : (M * P * Real.sqrt I + A * I * (P ^ 2 * L / w)) / 2 = (M * Xv + A * Yv) / 2 := by
      rw [hXv, hYv]; ring
    rw [goal_eq]
    have hexp : C * (Xv + (M + Real.sqrt A) * Yv) = C * Xv + C * M * Yv + C * Real.sqrt A * Yv := by
      ring
    have hMX : 0 ≤ M * Xv := by positivity
    have hAY : 0 ≤ A * Yv := by positivity
    rw [hexp] at hnorm
    linarith
  · push Not at hsm
    rcases eq_or_lt_of_le hI0 with h0 | hpos
    · have hba : b = a := by simp only [I] at h0; linarith
      rw [hba, sub_self, norm_zero]
      linarith
    · have hwP1 : w / P ≤ 1 / 128 := by rw [div_le_iff₀ hP0]; linarith
      have hwP0 : 0 ≤ w / P := by positivity
      have hbig : (w / P) ^ 2 ≤ I := by
        by_cases hI1 : I ≤ 1
        · exact (hsm hpos hI1).le
        · nlinarith
      have hsI : w / P ≤ Real.sqrt I :=
        (le_abs_self _).trans (Real.abs_le_sqrt hbig)
      have hPs : w ≤ P * Real.sqrt I := by
        rw [div_le_iff₀ hP0] at hsI; linarith
      have : 32 * w ≤ M * P * Real.sqrt I := by
        rw [mul_assoc]; nlinarith
      linarith

end OMA.VMRamp

theorem leaf_main :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.VMRamp.solution

end OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

namespace VlasovBootstrapStep
open Set

variable {E : Type} [SeminormedAddCommGroup E]

def Jp (W : ℝ → E) (τ M A P L c : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ τ →
    (∀ t ∈ Icc a b, Real.sqrt (1 + ‖W t‖ ^ 2) ∈ Icc ((2:ℝ) ^ n / 8) (8 * 2 ^ n)) →
    ‖W b - W a‖ ≤ (M * P * Real.sqrt (b - a) + A * (b - a) * (P ^ 2 * L / 2 ^ n)) / c

lemma small (C K δ x : ℝ) (hC : 0 ≤ C) (hK : 0 < K) (hδ : δ = (K / (2 * (C + 1))) ^ 2)
    (hx : 0 ≤ x) (hxδ : x ≤ δ) : C * x ≤ K / 2 * Real.sqrt x := by
  have hs : Real.sqrt x ≤ K / (2 * (C + 1)) := by
    rw [Real.sqrt_le_left (by positivity), ← hδ]; exact hxδ
  have hs0 := Real.sqrt_nonneg x
  have hxx : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
  have h1 : C * Real.sqrt x ≤ K / 2 := by
    calc C * Real.sqrt x ≤ C * (K / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs hC
      _ = K / 2 * (C / (C + 1)) := by field_simp
      _ ≤ K / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = K / 2 := mul_one _
  calc C * x = (C * Real.sqrt x) * Real.sqrt x := by rw [mul_assoc, ← hxx]
    _ ≤ K / 2 * Real.sqrt x := mul_le_mul_of_nonneg_right h1 hs0

theorem boot {α : Type} (V : α → ℝ → E) (K : Set α) (T M A P L C : ℝ)
    (hT : 0 ≤ T) (hM : 0 < M) (hA : 0 ≤ A) (hP : 0 < P) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hLip : ∀ z ∈ K, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖V z b - V z a‖ ≤ C * |b - a|)
    (hboot : ∀ τ ∈ Icc 0 T, (∀ z ∈ K, Jp (V z) τ M A P L 1) → ∀ z ∈ K, Jp (V z) τ M A P L 2) :
    ∀ z ∈ K, Jp (V z) T M A P L 1 := by
  set δ := (M * P / (2 * (C + 1))) ^ 2 with hδ
  have hMP : 0 < M * P := mul_pos hM hP
  have hδpos : 0 < δ := by positivity
  let G := fun τ : ℝ => ∀ z ∈ K, Jp (V z) τ M A P L 1
  have mono : ∀ τ τ', τ' ≤ τ → G τ → G τ' := by
    intro τ τ' h hG z hz n a b ha hab hb hband
    exact hG z hz n a b ha hab (hb.trans h) hband
  have base : G 0 := by
    intro z hz n a b ha hab hb _
    have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    subst h1 h2
    simp
  have step : ∀ τ ∈ Icc 0 T, G τ → G (min (τ + δ) T) := by
    intro τ hτ hG z hz n a b ha hab hb hband
    have h2 := hboot τ hτ hG z hz
    have hbT : b ≤ T := hb.trans (min_le_right _ _)
    have hbδ : b ≤ τ + δ := hb.trans (min_le_left _ _)
    have hY : 0 ≤ P ^ 2 * L / 2 ^ n := by positivity
    have hs := Real.sqrt_nonneg (b - a)
    have hAY : 0 ≤ A * (b - a) * (P ^ 2 * L / 2 ^ n) :=
      mul_nonneg (mul_nonneg hA (by linarith)) hY
    by_cases hbτ : b ≤ τ
    · exact hG z hz n a b ha hab hbτ hband
    rw [not_le] at hbτ
    rw [div_one]
    by_cases haτ : a ≤ τ
    · have e0 := norm_sub_le_norm_sub_add_norm_sub (V z b) (V z τ) (V z a)
      have e1 := hLip z hz τ hτ b ⟨by linarith, hbT⟩
      rw [abs_of_nonneg (by linarith)] at e1
      have e2 := h2 n a τ ha haτ le_rfl (fun t ht => hband t ⟨ht.1, ht.2.trans hbτ.le⟩)
      have e3 := small C (M * P) δ (b - τ) hC hMP hδ (by linarith) (by linarith)
      have e4 : Real.sqrt (b - τ) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith)
      have e5 : Real.sqrt (τ - a) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith)
      have e6 : M * P * Real.sqrt (τ - a) ≤ M * P * Real.sqrt (b - a) :=
        mul_le_mul_of_nonneg_left e5 hMP.le
      have e7 : A * (τ - a) * (P ^ 2 * L / 2 ^ n) ≤ A * (b - a) * (P ^ 2 * L / 2 ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) hY
      have e8 : M * P / 2 * Real.sqrt (b - τ) ≤ M * P / 2 * Real.sqrt (b - a) :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
      linarith
    · rw [not_le] at haτ
      have e1 := hLip z hz a ⟨ha, hab.trans hbT⟩ b ⟨by linarith, hbT⟩
      rw [abs_of_nonneg (by linarith)] at e1
      have e3 := small C (M * P) δ (b - a) hC hMP hδ (by linarith) (by linarith)
      have e9 : 0 ≤ M * P * Real.sqrt (b - a) := mul_nonneg hMP.le hs
      linarith
  have iter : ∀ k : ℕ, G (min (k * δ) T) := by
    intro k
    induction k with
    | zero => simpa [min_eq_left hT] using base
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * δ := by positivity
      have h := step (min (k * δ) T) ⟨le_min hk hT, min_le_right _ _⟩ ih
      apply mono _ _ _ h
      refine le_min ?_ (min_le_right _ _)
      rw [← min_add_add_right]
      push_cast
      exact min_le_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have hkT : T ≤ k * δ := by rwa [div_le_iff₀ hδpos] at hk
  have := iter k
  rwa [min_eq_right hkT] at this

end VlasovBootstrapStep

theorem leaf_main :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro α V K T M A P L C _ _ hT hM hA hP hL hC hLip hboot
  exact VlasovBootstrapStep.boot V K T M A P L C hT hM hA hP hL hC hLip hboot

end OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open Set Filter Topology in
theorem leaf_main :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro α _ V K T R Q₀ q hT hK hV h0 hex
  have hq : Continuous q := Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  clear_value q
  have hFc : Continuous (fun w : ℝ × α => q (V w.2 w.1)) := hq.comp hV
  have hzc : ∀ t, Continuous (fun z => q (V z t)) := fun t =>
    hFc.comp (Continuous.prodMk (continuous_const : Continuous fun _ : α => t) continuous_id)
  have htc : ∀ z, Continuous (fun t => q (V z t)) := fun z =>
    hFc.comp (Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : ℝ => z))
  obtain ⟨t0, ht0, z0, hz0, hR⟩ := hex
  have hne : K.Nonempty := ⟨z0, hz0⟩
  have hbdd : ∀ t, BddAbove ((fun z => q (V z t)) '' K) := fun t =>
    hK.bddAbove_image (hzc t).continuousOn
  have hle : ∀ t, ∀ z ∈ K, q (V z t) ≤ sSup ((fun z => q (V z t)) '' K) := fun t z hz =>
    le_csSup (hbdd t) ⟨z, hz, rfl⟩
  refine ⟨fun t => sSup ((fun z => q (V z t)) '' K), ?_,
    (hK.continuous_sSup (f := fun t z => q (V z t)) hFc).continuousOn,
    fun t _ z hz => hle t z hz, fun t _ => ?_, ?_⟩
  · exact csSup_le (hne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact h0 z hz)
  · obtain ⟨z, hz, hzeq⟩ := (hK.image_of_continuousOn (hzc t).continuousOn).sSup_mem (hne.image _)
    exact ⟨z, hz, hzeq.symm⟩
  · rcases lt_or_eq_of_le ht0.2 with hlt | heq
    · exact ⟨t0, ⟨ht0.1, hlt⟩, hR.le.trans (hle t0 z0 hz0)⟩
    · subst heq
      have hev : ∀ᶠ s in 𝓝 t0, R < q (V z0 s) := (htc z0).continuousAt.eventually (lt_mem_nhds hR)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨max (t0 - ε / 2) (t0 / 2), ⟨?_, ?_⟩, ?_⟩
      · exact le_trans (by linarith) (le_max_right _ _)
      · exact max_lt (by linarith) (by linarith)
      · have hd : dist (max (t0 - ε / 2) (t0 / 2)) t0 < ε := by
          rw [Real.dist_eq, abs_lt]
          constructor
          · have := le_max_left (t0 - ε / 2) (t0 / 2)
            linarith
          · have : max (t0 - ε / 2) (t0 / 2) < t0 := max_lt (by linarith) (by linarith)
            linarith
        exact (hball hd).le.trans (hle _ z0 hz0)

end OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H1.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2

namespace PassageCertificate
open Set
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations (Vec)
noncomputable section
def q (v : Vec) := Real.sqrt (1+‖v‖^2)
lemma continuous_q : Continuous q := by unfold q; fun_prop
lemma q_lipschitz (v w : Vec) : |q w-q v| ≤ ‖w-v‖ := by
  have ha (v : Vec) : (q v)^2=1+‖v‖^2 := Real.sq_sqrt (by positivity)
  have hb (v : Vec) : ‖v‖ ≤ q v := by
    have hq : 0 ≤ q v := Real.sqrt_nonneg _
    nlinarith [ha v]
  have hh (v w : Vec) : q w ≤ q v + ‖w-v‖ := by
    have h := norm_add_le (w-v) v
    rw [sub_add_cancel] at h
    have h' : ‖w‖ ≤ ‖v‖+‖w-v‖ := by simpa [add_comm] using h
    nlinarith only [sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg v, norm_nonneg (w-v)] : -(‖v‖+‖w-v‖) ≤ ‖w‖) h',ha w,ha v,mul_le_mul_of_nonneg_right (hb v) (norm_nonneg (w-v)),hb v,norm_nonneg v,norm_nonneg (w-v),Real.sqrt_nonneg (1+‖w‖^2)]
  have h1 := hh v w
  have h2 := hh w v
  rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma first_level_time {Q : ℝ → ℝ} {T R : ℝ}
    (hQ : ContinuousOn Q (Ico 0 T)) (hQ0 : Q 0 < R)
    (hex : ∃ t ∈ Ico 0 T, R ≤ Q t) :
    ∃ t ∈ Ioo 0 T, Q t=R ∧ ∀ s ∈ Ico 0 t, Q s<R := by
  obtain ⟨b,hb,hRb⟩ := hex
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 T := fun s hs => ⟨hs.1,hs.2.trans_lt hb.2⟩
  have hc := hQ.mono hsub
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc hb.1 hc ⟨hQ0.le,hRb⟩
  let S : Set ℝ := Icc 0 b ∩ Q ⁻¹' {R}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmin⟩ := hS.exists_isMinOn ⟨x,hx,hfx⟩ continuousOn_id
  have hfm : Q m=R := hm.2
  have hm0 : 0 < m := by
    apply lt_of_le_of_ne hm.1.1
    intro he
    rw [← he] at hfm
    linarith
  refine ⟨m,⟨hm0,hm.1.2.trans_lt hb.2⟩,hfm,?_⟩
  intro s hs
  by_contra hn
  have hQs : R ≤ Q s := le_of_not_gt hn
  obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hs.1
    (hc.mono (Icc_subset_Icc_right (hs.2.le.trans hm.1.2))) ⟨hQ0.le,hQs⟩
  have hyS : y ∈ S := ⟨⟨hy.1,hy.2.trans (hs.2.le.trans hm.1.2)⟩,hey⟩
  have hms : m ≤ s := (hmin hyS).trans hy.2
  exact (not_le_of_gt hs.2) hms

lemma last_level_time {Q : ℝ → ℝ} {t R : ℝ} (ht : 0 ≤ t)
    (hQ : ContinuousOn Q (Icc 0 t)) (hQ0 : Q 0 < R) (hRt : R < Q t) :
    ∃ s ∈ Ico 0 t, Q s=R ∧ ∀ u ∈ Ioc s t, R<Q u := by
  obtain ⟨x,hx,hfx⟩ := intermediate_value_Icc ht hQ ⟨hQ0.le,hRt.le⟩
  let S : Set ℝ := Icc 0 t ∩ Q ⁻¹' {R}
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hQ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn ⟨x,hx,hfx⟩ continuousOn_id
  have hfm : Q m=R := hm.2
  have hmt : m<t := by
    apply lt_of_le_of_ne hm.1.2
    intro he
    rw [he] at hfm
    linarith
  refine ⟨m,⟨hm.1.1,hmt⟩,hfm,?_⟩
  intro u hu
  by_contra hn
  have hQu : Q u ≤ R := le_of_not_gt hn
  have hu0 : 0 ≤ u := hm.1.1.trans hu.1.le
  obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hu.2
    (hQ.mono (Icc_subset_Icc_left hu0)) ⟨hQu,hRt.le⟩
  have hyS : y ∈ S := ⟨⟨hu0.trans hy.1,hy.2⟩,hey⟩
  have hum : u ≤ m := hy.1.trans (hmax hyS)
  exact (not_le_of_gt hu.1) hum

lemma first_level_bound {Q : ℝ → ℝ} {t R : ℝ} (hQt : Q t=R)
    (hfirst : ∀ s ∈ Ico 0 t, Q s<R) : ∀ s ∈ Icc 0 t, Q s≤R := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with he|he
  · simpa only [he,hQt] using (le_refl R)
  · exact (hfirst s ⟨hs.1,he⟩).le

lemma doubling_log_bound (N n : ℕ) :
    Real.log (2 + 1024 * (2 : ℝ)^(N+n)) ≤
      (Real.log 1026 + N * Real.log 2 + Real.log 2) * (n+1) := by
  have hp : 1 ≤ (2 : ℝ)^(N+n) := one_le_pow₀ (by norm_num)
  have h : 2 + 1024 * (2 : ℝ)^(N+n) ≤ 1026 * (2 : ℝ)^(N+n) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < 2 + 1024 * (2 : ℝ)^(N+n)) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hlog
  push_cast at hlog
  have h1026 : 0 ≤ Real.log 1026 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) h1026,
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h2)]
def IncrementBootstrap (V : ℝ → Vec) (T M A P L : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T →
    (∀ t ∈ Icc a b, (2 : ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2 : ℝ)^n) →
    ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2 : ℝ)^n)
def PopulationIncrement {α : Type*} (V : α → ℝ → Vec) (K : Set α)
    (T M A P₀ : ℝ) : Prop :=
  ∀ τ ∈ Ico 0 T, ∀ k : ℕ, P₀ ≤ (2 : ℝ)^k →
    (∀ t ∈ Icc 0 τ, ∀ z ∈ K, 1024*q (V z t) ≤ (2 : ℝ)^k) →
    ∀ z ∈ K, IncrementBootstrap (V z) τ M A (2^k) (Real.log (2+2^k))
theorem finite_passage {α : Type*} {M A P₀ Q₀ : ℝ} (hM : 0<M) (hA : 0<A) :
    ∃ A₀>0, ∃ N : ℕ, ∀ (k : ℕ) (T : ℝ) (V : α → ℝ → Vec) (K : Set α) (Q : ℝ → ℝ),
    Q 0 ≤ Q₀ → ContinuousOn Q (Ico 0 T) →
    (∀ z∈K, ContinuousOn (V z) (Ico 0 T)) →
    (∀ t∈Ico 0 T, ∀ z∈K, q (V z t)≤Q t) →
    (∀ t∈Ico 0 T, ∃ z∈K, Q t=q (V z t)) →
    PopulationIncrement V K T M A P₀ → (∃ u∈Ico 0 T, (2:ℝ)^(N+k)≤Q u) →
    ∃ t : ℕ → ℝ, 0≤t 0 ∧ t k≤T ∧ ∀ j<k, 0≤t (j+1)-t j ∧
      (1:ℝ)/2≤1024*M*Real.sqrt (t (j+1)-t j)+1024^2*A₀*(t (j+1)-t j)*((j:ℝ)+1) := by
  classical
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (max Q₀ P₀) (by norm_num : (1:ℝ)<2)
  let R : ℕ → ℝ := fun n=>(2:ℝ)^(N+n)
  have hRpos (n : ℕ) : 0<R n := by dsimp only [R]; positivity
  have hRN (n : ℕ) : (2:ℝ)^N ≤ R n := by
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N n)
  have hRP (n : ℕ) : P₀ ≤ 1024*R n := by
    have hP := ((le_max_right _ _).trans_lt hN).le.trans (hRN n)
    nlinarith only [hP,hRpos n]
  have hdouble (n : ℕ) : R (n+1)=2*R n := by
    dsimp only [R]
    rw [←Nat.add_assoc,pow_succ]
    ring
  let L := Real.log 1026+(N+1)*Real.log 2+Real.log 2
  have hL : 0 < L := by
    have h1 : 0 < Real.log 1026 := Real.log_pos (by norm_num)
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [L]
    positivity
  refine ⟨A*L,mul_pos hA hL,N,?_⟩
  intro k T V K Q hQ₀ hQ hV hmax hattain hincrement hcross
  have hR0 (n : ℕ) : Q 0<R n := hQ₀.trans_lt (((le_max_left _ _).trans_lt hN).trans_le (hRN n))
  have hex (n : ℕ) : ∃ τ ∈ Ioo 0 T, Q τ=R (min n k) ∧ ∀ u∈Ico 0 τ,Q u<R (min n k) := by
    obtain ⟨u,hu,hb⟩ := hcross
    exact first_level_time hQ (hR0 _) ⟨u,hu,(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.add_le_add_left (min_le_right n k) N)).trans hb⟩
  choose t ht he hf using hex
  refine ⟨t,(ht 0).1.le,(ht k).2.le,?_⟩
  intro n hn
  have hbig := he (n+1)
  have hfirst := hf (n+1)
  have hfirstl := hf n
  simp only [min_eq_left (show n+1≤k from hn)] at hbig hfirst
  simp only [min_eq_left hn.le] at hfirstl
  let τ := t (n+1)
  have hτ : τ ∈ Ioo 0 T := ht _
  have hτ' : τ∈Ico 0 T := ⟨hτ.1.le,hτ.2⟩
  have hbounded {u : ℝ} (hu : u∈Icc 0 τ) : Q u≤R (n+1) := first_level_bound hbig hfirst u hu
  obtain ⟨z,hz,hze⟩ := hattain τ hτ'
  have hzenergy : q (V z τ)=R (n+1) := hze.symm.trans hbig
  have hzero : 0<T := hτ.1.trans hτ.2
  obtain ⟨s,hs,hse,hlast⟩ := last_level_time hτ.1.le
    ((continuous_q.comp_continuousOn (hV z hz)).mono
      (show Icc (0:ℝ) τ⊆Ico 0 (T) from fun _ hu=>⟨hu.1,hu.2.trans_lt hτ.2⟩))
    ((hmax 0 ⟨le_rfl,hzero⟩ z hz).trans_lt (hR0 n))
    (show R n<q (V z τ) from by rw [hzenergy,hdouble]; linarith only [hRpos n])
  simp only [Function.comp_def] at hse hlast
  have hst : t n ≤ s := by
    by_contra hn
    have hslt : s < t n := lt_of_not_ge hn
    have hh := hfirstl s ⟨hs.1,hslt⟩
    have hdom := hmax s ⟨hs.1,hs.2.trans hτ.2⟩ z hz
    rw [hse] at hdom
    linarith only [hh,hdom]
  let Δ := τ-s
  have hΔ : 0≤Δ := sub_nonneg.mpr hs.2.le
  have hp : (2:ℝ)^(10+(N+(n+1)))=1024*R (n+1) := by
    rw [pow_add]
    norm_num [R]
  have hprefix : ∀ u∈Icc 0 τ,∀ y∈K,1024*q (V y u)≤(2:ℝ)^(10+(N+(n+1))) := by
    intro u hu y hy
    rw [hp]
    exact mul_le_mul_of_nonneg_left
      ((hmax u ⟨hu.1,hu.2.trans_lt hτ.2⟩ y hy).trans (hbounded hu)) (by norm_num)
  have hH := hincrement τ hτ' (10+(N+(n+1))) (by rw [hp]; exact hRP (n+1)) hprefix z hz
  have hband : ∀ u∈Icc s τ,(2:ℝ)^(N+(n+1))/8≤q (V z u) ∧
      q (V z u)≤8*(2:ℝ)^(N+(n+1)) := by
    intro u hu
    have hu0 : 0≤u := hs.1.trans hu.1
    have hlo : R n≤q (V z u) := by
      rcases eq_or_lt_of_le hu.1 with hh|hh
      · rw [←hh,hse]
      · exact (hlast u ⟨hh,hu.2⟩).le
    have hup := (hmax u ⟨hu0,hu.2.trans_lt hτ.2⟩ z hz).trans (hbounded ⟨hu0,hu.2⟩)
    change R (n+1)/8≤_ ∧ _≤8*R (n+1)
    rw [hdouble] at *
    constructor <;> linarith only [hlo,hup,hRpos n]
  have hi := hH (N+(n+1)) s τ hs.1 hs.2.le le_rfl hband
  rw [hp] at hi
  have hlow : R (n+1)/2 ≤ ‖V z τ-V z s‖ := by
    have hh := q_lipschitz (V z s) (V z τ)
    rw [hzenergy,hse] at hh
    have heq : R (n+1)-R n=R (n+1)/2 := by rw [hdouble]; ring
    rw [heq,abs_of_pos (half_pos (hRpos (n+1)))] at hh
    exact hh
  have heq : M*(1024*R (n+1))*Real.sqrt Δ+
      A*Δ*((1024*R (n+1))^2*Real.log (2+1024*R (n+1))/R (n+1)) =
      R (n+1)*(1024*M*Real.sqrt Δ+1024^2*A*Δ*Real.log (2+1024*R (n+1))) := by
    field_simp
  change ‖V z τ-V z s‖ ≤ M*(1024*R (n+1))*Real.sqrt Δ+
    A*Δ*((1024*R (n+1))^2*Real.log (2+1024*R (n+1))/R (n+1)) at hi
  rw [heq] at hi
  have hres : (1:ℝ)/2≤1024*M*Real.sqrt Δ+1024^2*A*Δ*Real.log (2+1024*R (n+1)) := by
    have hh := hlow.trans hi
    have hpR := hRpos (n+1)
    nlinarith only [hh,hpR]
  have hlog : Real.log (2+1024*R (n+1))≤L*(n+1) := by
    simpa only [R,L,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.cast_add,Nat.cast_one]
      using doubling_log_bound (N+1) n
  have hd : Δ ≤ t (n+1)-t n := sub_le_sub_left hst _
  refine ⟨hΔ.trans hd,?_⟩
  calc
    _ ≤ 1024*M*Real.sqrt Δ + 1024^2*A*Δ*(L*(n+1)) := hres.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1024^2*A*Δ)))
    _ ≤ 1024*M*Real.sqrt (t (n+1)-t n) + 1024^2*A*(t (n+1)-t n)*(L*(n+1)) := by gcongr
    _ = _ := by ring
end
end PassageCertificate
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro α M A P₀ Q₀ hm ha
  obtain ⟨B,hB,N,h⟩ := PassageCertificate.finite_passage (α:=α) (P₀:=P₀) (Q₀:=Q₀) hm ha
  exact ⟨B,hB,N,fun k T V K Q ⟨hi,hq,hv,hmax,hatt,hinc,hc⟩ => h k T V K Q hi hq hv hmax hatt hinc hc⟩

end OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H2

namespace SITransport
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped Pointwise
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def gammaN (v : Vec) := Real.sqrt (1 + ‖v‖^2)
def vel (v : Vec) := (gammaN v)⁻¹ • v
def moment (a : ι) := P.mass a * P.c
def kappa (a : ι) := P.charge a / (P.mass a * P.c^2)
theorem velocity_scale (a : ι) (v : Vec) : velocity P a (moment P a • v) = P.c • vel v := by
  have hm := P.mass_pos a
  have hc := P.c_pos
  have h : 0 < P.mass a * P.c := mul_pos hm hc
  simp only [moment,velocity,vel,gammaN,norm_smul, Real.norm_eq_abs,abs_of_pos h,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 h.ne'),smul_smul]
  congr 1
  field_simp
  <;> ring
def normSol (s : Solution ι) : Solution ι where
  f a z := (moment P a)^3 * s.f a (P.c⁻¹ * z.1,z.2.1,moment P a • z.2.2)
  E z := s.E (P.c⁻¹ * z.1,z.2)
  B z := P.c • s.B (P.c⁻¹ * z.1,z.2)
theorem hm (a : ι) : 0 < moment P a := mul_pos (P.mass_pos a) P.c_pos
theorem partial_mul (g : Vec → ℝ) (a : ℝ) (x : Vec) (i) : partialDeriv (fun y => a * g y) x i = a * partialDeriv g x i := by
  unfold partialDeriv; change fderiv ℝ (a • g) x _ = _; rw [fderiv_const_smul_field]; rfl
theorem DT {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (a b t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) : derivWithin (fun u => b • f (a*u)) (Ici 0) t = (b*a) • derivWithin f (Ici 0) (a*t) := by
  have hs : a • (Ici (0:ℝ)) = Ici 0 := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; exact mul_nonneg ha.le hy
    · intro hx; exact ⟨x/a,div_nonneg hx ha.le, by change a*(x/a)=x; field_simp⟩
  change derivWithin (b • (fun u => f (a • u))) _ _ = _
  rw [derivWithin_const_smul_field]; unfold derivWithin; rw [fderivWithin_comp_smul a (uniqueDiffOn_Ici _ t ht),hs]; simp [smul_smul]
theorem DP (g : Vec → ℝ) (a b : ℝ) (x : Vec) (i) : partialDeriv (fun y => b * g (a • y)) x i = (b*a) * partialDeriv g (a • x) i := by
  rw [partial_mul]; unfold partialDeriv; rw [fderiv_comp_smul]; simp [mul_assoc]
def vr (s : Solution ι) (a : ι) (t : ℝ) (x p : Vec) := derivWithin (fun u => s.f a (u,x,p)) (Ici 0) t + (∑ i, velocity P a p i * partialDeriv (fun y => s.f a (t,y,p)) x i) + P.charge a * (∑ i, (s.E (t,x) + cross (velocity P a p) (s.B (t,x))) i * partialDeriv (fun w => s.f a (t,x,w)) p i)
def vn (s : Solution ι) (a : ι) (t : ℝ) (x p : Vec) := derivWithin (fun u => s.f a (u,x,p)) (Ici 0) t + (∑ i, vel p i * partialDeriv (fun y => s.f a (t,y,p)) x i) + (∑ i, (kappa P a • (s.E (t,x) + cross (vel p) (s.B (t,x)))) i * partialDeriv (fun w => s.f a (t,x,w)) p i)
theorem cross_shift (a : ℝ) (u b : Vec) : cross (a • u) b = cross u (a • b) := by ext i; fin_cases i <;> simp [cross,PiLp.smul_apply] <;> ring
theorem vr_scale (s : Solution ι) (a : ι) (t : ℝ) (ht : 0 ≤ t) (x p : Vec) : vn P (normSol P s) a t x p = ((moment P a)^3 * P.c⁻¹) * vr P s a (P.c⁻¹*t) x (moment P a • p) := by
  unfold vn vr normSol; dsimp only
  rw [show derivWithin (fun u => moment P a ^ 3 * s.f a (P.c⁻¹*u,x,moment P a • p)) (Ici 0) t = _ from DT (fun u => s.f a (u,x,moment P a • p)) _ _ t (inv_pos.mpr P.c_pos) ht,velocity_scale,cross_shift]
  have hp (i : Fin 3) := DP (fun w => s.f a (P.c⁻¹*t,x,w)) (moment P a) ((moment P a)^3) p i
  simp only [hp,partial_mul,PiLp.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · congr 1; apply Finset.sum_congr rfl; intro i _; field_simp [P.c_pos.ne']
  · apply Finset.sum_congr rfl; intro i _; unfold kappa moment; field_simp [P.c_pos.ne',(P.mass_pos a).ne']
end
end SITransport
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations SITransport MeasureTheory Set
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H2 := by
  intro ι _ P s t ht v m n u h i x p
  have hh := h i x ((moment P i)⁻¹ • p)
  change vn P (normSol P s) i t x ((moment P i)⁻¹ • p) = 0 at hh
  rw [vr_scale P s i t ht, mul_eq_zero] at hh
  have hz : (moment P i)^3 * P.c⁻¹ ≠ 0 := mul_ne_zero (pow_ne_zero _ (hm P i).ne') (inv_ne_zero P.c_pos.ne')
  change vr P s i (P.c⁻¹*t) x p = 0
  simpa only [smul_smul,mul_inv_cancel₀ (hm P i).ne',one_smul] using hh.resolve_left hz

end OMAProof.Leaf_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H3 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H1_R1_H3

namespace SITransport
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set
open scoped Pointwise
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def gammaN (v : Vec) := Real.sqrt (1 + ‖v‖^2)
def vel (v : Vec) := (gammaN v)⁻¹ • v
def moment (a : ι) := P.mass a * P.c
def weight (a : ι) := P.charge a / P.ε₀
theorem velocity_scale (a : ι) (v : Vec) : velocity P a (moment P a • v) = P.c • vel v := by
  have hm := P.mass_pos a
  have hc := P.c_pos
  have h : 0 < P.mass a * P.c := mul_pos hm hc
  simp only [moment,velocity,vel,gammaN,norm_smul, Real.norm_eq_abs,abs_of_pos h,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 h.ne'),smul_smul]
  congr 1
  field_simp
  <;> ring
def fNorm (g : ι → Phase → ℝ) (a : ι) (z : Phase) := (moment P a)^3 * g a (z.1,moment P a • z.2)
theorem jac {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (h : 0 < r) (g : Vec → F) : (r^3) • (∫ p : Vec, g (r • p)) = ∫ p, g p := by
  rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := h.le)]
  simp [Vec, smul_smul, h.ne']
theorem rho (g : ι → Phase → ℝ) (x : Vec) : (∑ a, weight P a * ∫ v : Vec, fNorm P g a (x,v)) = chargeDensity P g x / P.ε₀ := by
  rw [chargeDensity, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
  unfold fNorm; rw [integral_const_mul]
  rw [show (moment P a)^3 * (∫ v : Vec, g a (x,moment P a • v)) = _ from jac _ (mul_pos (P.mass_pos a) P.c_pos) (fun v => g a (x,v))]; unfold weight; ring
theorem current (g : ι → Phase → ℝ) (x : Vec) : (P.c * P.ε₀) • (∑ a, weight P a • ∫ v : Vec, fNorm P g a (x,v) • vel v) = currentDensity P g x := by
  rw [currentDensity,Finset.smul_sum]; apply Finset.sum_congr rfl; intro a _
  rw [← jac (moment P a) (mul_pos (P.mass_pos a) P.c_pos) (fun p => g a (x,p) • velocity P a p)]
  simp only [fNorm,velocity_scale, mul_smul, integral_smul,smul_comm (g a _) P.c]
  simp only [smul_smul]
  congr 1; unfold weight; field_simp [P.ε₀_pos.ne']
theorem partial_mul (g : Vec → ℝ) (a : ℝ) (x : Vec) (i) : partialDeriv (fun y => a * g y) x i = a * partialDeriv g x i := by
  unfold partialDeriv; change fderiv ℝ (a • g) x _ = _; rw [fderiv_const_smul_field]; rfl
theorem div_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : divergence (fun y => b • F y) x = b * divergence F x := by
  unfold divergence; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply partial_mul
theorem DT {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (a b t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) : derivWithin (fun u => b • f (a*u)) (Ici 0) t = (b*a) • derivWithin f (Ici 0) (a*t) := by
  have hs : a • (Ici (0:ℝ)) = Ici 0 := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; exact mul_nonneg ha.le hy
    · intro hx; exact ⟨x/a,div_nonneg hx ha.le, by change a*(x/a)=x; field_simp⟩
  change derivWithin (b • (fun u => f (a • u))) _ _ = _
  rw [derivWithin_const_smul_field]; unfold derivWithin; rw [fderivWithin_comp_smul a (uniqueDiffOn_Ici _ t ht),hs]; simp [smul_smul]
theorem curl_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : curl (fun y => b • F y) x = b • curl F x := by
  ext i; fin_cases i <;> simp [curl,PiLp.smul_apply,partial_mul,mul_sub]
theorem amp (e b j : Vec) : (P.c⁻¹ • e - P.c • b = -j) ↔ (b = P.μ₀ • ((P.c*P.ε₀) • j) + (P.μ₀ * P.ε₀) • e) := by
  have hm : P.μ₀ * P.ε₀ = P.c⁻¹ * P.c⁻¹ := by field_simp [P.c_pos.ne']; nlinarith [P.maxwell_const]
  have hj : P.μ₀ * (P.c * P.ε₀) = P.c⁻¹ := by rw [mul_left_comm,hm]; field_simp
  rw [smul_smul,hj,hm]; constructor
  · intro h; have hh := congrArg (P.c⁻¹ • ·) h
    simp only [smul_sub,smul_neg,smul_smul,inv_mul_cancel₀ P.c_pos.ne',one_smul] at hh; abel_nf at *; linear_combination (norm := abel) -hh
  · rintro rfl; simp [smul_add,smul_smul,P.c_pos.ne']
theorem far (b e : Vec) : (b + e = 0) ↔ (e = -b) := by rw [eq_neg_iff_add_eq_zero,add_comm]
end
end SITransport
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations SITransport MeasureTheory Set
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H3 := by
  intro ι _ P s t ht v m n u h
  obtain ⟨ha,hf,hd,hdB⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    have hh := ha x
    have dt := DT (fun u => s.E (u,x)) P.c⁻¹ 1 t (inv_pos.mpr P.c_pos) ht
    simp only [one_smul,one_mul] at dt
    rw [← current P]
    apply (amp P _ _ _).mp
    simpa only [n,dt,curl_scale,weight,fNorm,vel,gammaN,v,m,moment,u] using hh
  · intro x
    apply (far _ _).mp
    have hh := hf x
    simpa only [n,DT (fun u => s.B (u,x)) _ _ t (inv_pos.mpr P.c_pos) ht,mul_inv_cancel₀ P.c_pos.ne',one_smul] using hh
  · intro x; rw [← rho P]; exact hd x
  · intro x; have hh := hdB x; change divergence (fun y => P.c • s.B (u,y)) x = 0 at hh
    rw [div_scale,mul_eq_zero] at hh; exact hh.resolve_left P.c_pos.ne'

end OMAProof.Leaf_R1_H1_R1_H3


/-! ### Step R1.H2.R1.H1 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H2_R1_H1

section

namespace OAI

/-! The one-species relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

def rho (g : Phase → ℝ) (x : Vec) : ℝ := ∫ v : Vec, g (x, v)
def current (g : Phase → ℝ) (x : Vec) : Vec :=
  ∫ v : Vec, g (x, v) • velocity v




structure Solution where
  f : Particle
  E : Field
  B : Field

def particleHalfSpace : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def fieldHalfSpace : Set (ℝ × Vec) := {z | 0 ≤ z.1}

def TimeContinuousL2 (F : Field) : Prop :=
  ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec),
    ContinuousOn F₂ (Ici 0) ∧
    ∀ t, 0 ≤ t → (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => F (t, x))


def CompactOnFiniteHorizons (s : Solution) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ t ∈ Icc 0 T, tsupport (fun z => s.f (t, z)) ⊆ K




end RVM
end

end OAI

end

section

namespace OAI

/-! Elementary relativistic geometry needed by the retarded-force identity. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM

lemma q_pos (v : Vec) : 0 < q v := by
  exact Real.sqrt_pos.2 (by positivity)

lemma q_sq (v : Vec) : q v ^ 2 = 1 + ‖v‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

lemma norm_lt_q (v : Vec) : ‖v‖ < q v := by
  have hp := q_pos v
  have hs := q_sq v
  nlinarith [sq_nonneg ‖v‖, norm_nonneg v]

lemma norm_velocity_lt_one (v : Vec) : ‖velocity v‖ < 1 := by
  rw [velocity, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (q_pos v))]
  rw [← div_eq_inv_mul]
  exact (div_lt_one (q_pos v)).2 (norm_lt_q v)




lemma dot_smul_left (r : ℝ) (a b : Vec) : dot (r • a) b = r * dot a b := by
  simp [dot, mul_assoc, Finset.mul_sum]




lemma dot_eq_inner (a b : Vec) : dot a b = inner ℝ a b := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

lemma dot_self (a : Vec) : dot a a = ‖a‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]




































open scoped Topology

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology





lemma hasDerivAt_particle_energy {V : ℝ → Vec} {K : Vec} {s : ℝ}
    (hV : HasDerivAt V K s) :
    HasDerivAt (fun t => q (V t)) (dot (velocity (V s)) K) s := by
  have hp : 1+‖V s‖^2 ≠ 0 := ne_of_gt (by positivity)
  have h := ((hV.norm_sq).const_add 1).sqrt hp
  convert h using 1 <;> try rfl
  rw [velocity, dot_smul_left, dot_eq_inner]
  dsimp [q]
  have hq : Real.sqrt (1+‖V s‖^2) ≠ 0 := ne_of_gt (q_pos (V s))
  field_simp

lemma hasDerivAt_particle_velocity {V : ℝ → Vec} {K : Vec} {s : ℝ}
    (hV : HasDerivAt V K s) :
    HasDerivAt (fun t => velocity (V t))
      ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s := by
  have hq := hasDerivAt_particle_energy hV
  have h := (hq.inv (ne_of_gt (q_pos (V s)))).smul hV
  convert h using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply, velocity, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring



lemma contDiff_q {k : ℕ∞ω} : ContDiff ℝ k q := by
  exact ((contDiff_const : ContDiff ℝ k (fun _ : Vec => (1 : ℝ))).add
    (contDiff_id.norm_sq ℝ)).sqrt (fun v => by positivity)

lemma contDiff_velocity {k : ℕ∞ω} : ContDiff ℝ k velocity := by
  exact (contDiff_q.inv (fun v => ne_of_gt (q_pos v))).smul contDiff_id

lemma contDiff_cross {k : ℕ∞ω} : ContDiff ℝ k (fun z : Vec × Vec => cross z.1 z.2) := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1)
    fun_prop
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2)
    fun_prop
  · change ContDiff ℝ k (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0)
    fun_prop




lemma sum_basis (v : Vec) : ∑ i : Fin 3, v i • basis i = v := by
  ext j
  simp [basis, Pi.single_apply]

lemma clm_sum_basis (L : Vec →L[ℝ] ℝ) (v : Vec) :
    L v = ∑ i : Fin 3, v i * L (basis i) := by
  conv_lhs => rw [← sum_basis v]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma full_directional_derivative {f : Particle} {t : ℝ} {x v u K : Vec}
    (hf : DifferentiableAt ℝ f (t,x,v)) :
    fderiv ℝ f (t,x,v) (1,u,K) =
      deriv (fun t' => f (t',x,v)) t +
      (∑ i : Fin 3, u i * spatialPartial (fun y => f (t,y,v)) x i) +
      (∑ i : Fin 3, K i * spatialPartial (fun v' => f (t,x,v')) v i) := by
  let L := fderiv ℝ f (t,x,v)
  have hT := hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x,v)))
  have hιX : HasFDerivAt (fun y : Vec => (t,y,v))
      ((0 : Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x := by
    exact (hasFDerivAt_const t x).prodMk
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have hιV : HasFDerivAt (fun y : Vec => (t,x,y))
      ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v := by
    exact (hasFDerivAt_const t v).prodMk
      ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have hX := hf.hasFDerivAt.comp x hιX
  have hV := hf.hasFDerivAt.comp v hιV
  have ht : deriv (fun t' => f (t',x,v)) t = L (1,0,0) := by
    have h := hT.deriv
    exact h
  have hx : fderiv ℝ (fun y => f (t,y,v)) x u = L (0,u,0) := by
    have h := congrArg (fun F : Vec →L[ℝ] ℝ => F u) hX.fderiv
    convert h using 1 <;> rfl
  have hv : fderiv ℝ (fun v' => f (t,x,v')) v K = L (0,0,K) := by
    have h := congrArg (fun F : Vec →L[ℝ] ℝ => F K) hV.fderiv
    convert h using 1 <;> rfl
  change L (1,u,K) = deriv (fun t' => f (t',x,v)) t +
    (∑ i : Fin 3, u i * fderiv ℝ (fun y => f (t,y,v)) x (basis i)) +
    (∑ i : Fin 3, K i * fderiv ℝ (fun v' => f (t,x,v')) v (basis i))
  rw [← clm_sum_basis, ← clm_sum_basis, ht, hx, hv]
  rw [← map_add, ← map_add]
  congr 1
  ext <;> simp


lemma particle_differentiableAt_positive {s : Solution}
    (hreg : ContDiffOn ℝ 1 s.f particleHalfSpace) {t : ℝ} (ht : 0 < t) (x v : Vec) :
    DifferentiableAt ℝ s.f (t,x,v) := by
  have hnhds : particleHalfSpace ∈ nhds (t,x,v) := by
    have hopen : IsOpen {z : ℝ × Phase | 0 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    apply Filter.mem_of_superset (hopen.mem_nhds ht)
    intro z hz
    change 0 ≤ z.1
    exact le_of_lt hz
  exact ((hreg (t,x,v) ht.le).contDiffAt hnhds).differentiableAt (by norm_num)





lemma cross_dot_square (a b : Vec) :
    dot (cross a b) (cross a b) = dot a a * dot b b - (dot a b)^2 := by
  simp [dot, cross, Fin.sum_univ_succ]
  ring

lemma norm_cross_le (a b : Vec) : ‖cross a b‖ ≤ ‖a‖*‖b‖ := by
  have h := cross_dot_square a b
  simp only [dot_self] at h
  nlinarith [norm_nonneg (cross a b), norm_nonneg a, norm_nonneg b,
    mul_nonneg (norm_nonneg a) (norm_nonneg b), sq_nonneg (dot a b)]




lemma fderiv_velocity_apply (v h : Vec) :
    fderiv ℝ velocity v h = (q v)⁻¹ • (h-dot (velocity v) h • velocity v) := by
  have hc : HasDerivAt (fun r : ℝ => v+r • h) h 0 := by
    have hh := (hasDerivAt_const (0 : ℝ) v).add
      ((hasDerivAt_id (0 : ℝ)).smul_const h)
    change HasDerivAt (fun r : ℝ => v+r • h) (0+(1 : ℝ) • h) 0 at hh
    simpa only [zero_add, one_smul] using hh
  have hv : HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0 : ℝ) • h) := by
    simpa only [zero_smul, add_zero] using
      (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v).hasFDerivAt
  have h₁ := hv.comp_hasDerivAt 0 hc
  have h₂ := hasDerivAt_particle_velocity hc
  have he := h₁.unique h₂
  simpa using he

lemma spatialPartial_velocity (v : Vec) (i j : Fin 3) :
    spatialPartial (fun w => velocity w j) v i =
      (q v)⁻¹ * ((if i=j then 1 else 0)-velocity v i*velocity v j) := by
  have hv : DifferentiableAt ℝ velocity v := contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v
  have hj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
  have hp := congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i)) hj.fderiv
  have h : spatialPartial (fun w => velocity w j) v i =
      (fderiv ℝ velocity v (basis i)) j := by
    convert hp using 1 <;> rfl
  rw [h, fderiv_velocity_apply]
  simp [basis, dot, eq_comm]

lemma spatialPartial_mul {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    spatialPartial (fun y => f y*g y) x i =
      f x*spatialPartial g x i+g x*spatialPartial f x i := by
  change fderiv ℝ (f*g) x (basis i) = _
  rw [fderiv_mul hf hg]
  rfl

lemma spatialPartial_sub {f g : Vec → ℝ} {x : Vec}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    spatialPartial (fun y => f y-g y) x i =
      spatialPartial f x i-spatialPartial g x i := by
  change fderiv ℝ (f-g) x (basis i) = _
  rw [fderiv_sub hf hg]
  rfl

lemma divergence_magnetic_force (v B : Vec) :
    divergence (fun w => cross (velocity w) B) v = 0 := by
  have hd (j : Fin 3) : DifferentiableAt ℝ (fun w : Vec => velocity w j) v :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) j).differentiableAt.comp v
      (contDiff_velocity.differentiable (by simp : (1 : ℕ∞ω) ≠ 0) v)
  simp only [divergence, Fin.sum_univ_succ]
  change spatialPartial (fun w => velocity w 1 * B 2 - velocity w 2 * B 1) v 0 +
    (spatialPartial (fun w => velocity w 2 * B 0 - velocity w 0 * B 2) v 1 +
    (spatialPartial (fun w => velocity w 0 * B 1 - velocity w 1 * B 0) v 2 + 0)) = 0
  simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
    spatialPartial_mul (hd _) (differentiableAt_const _), spatialPartial_velocity]
  simp [spatialPartial]
  ring

lemma divergence_cross {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => cross (F y) (G y)) x =
      dot (G x) (curl F x) - dot (F x) (curl G x) := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  simp only [divergence, Fin.sum_univ_succ]
  change spatialPartial (fun y => F y 1 * G y 2 - F y 2 * G y 1) x 0 +
    (spatialPartial (fun y => F y 2 * G y 0 - F y 0 * G y 2) x 1 +
    (spatialPartial (fun y => F y 0 * G y 1 - F y 1 * G y 0) x 2+0)) = _
  have hm (i j k : Fin 3) :
      spatialPartial ((fun y => F y i) * (fun y => G y j)) x k =
        F x i * spatialPartial (fun y => G y j) x k +
        G x j * spatialPartial (fun y => F y i) x k :=
    spatialPartial_mul (hf i) (hg j) k
  have hs (i j k l r : Fin 3) := spatialPartial_sub ((hf i).mul (hg j)) ((hf k).mul (hg l)) r
  simp only [Pi.mul_apply] at hs
  simp only [hs, hm]
  simp [dot, curl, Fin.sum_univ_succ]
  ring

lemma hasDerivAt_field_energy {E B : ℝ → Vec} {e b : Vec} {t : ℝ}
    (he : HasDerivAt E e t) (hb : HasDerivAt B b t) :
    HasDerivAt (fun s => (‖E s‖^2+‖B s‖^2)/2)
      (dot (E t) e + dot (B t) b) t := by
  have h := (he.norm_sq.add hb.norm_sq).div_const 2
  have h2 : (2 * inner ℝ (E t) e + 2 * inner ℝ (B t) b) / 2 = dot (E t) e + dot (B t) b := by
    rw [← dot_eq_inner, ← dot_eq_inner]; ring
  rw [h2] at h
  exact h

lemma maxwell_energy_balance {E B : Field} {j : Vec} {t : ℝ} {x : Vec}
    (hE : DifferentiableAt ℝ E (t,x)) (hB : DifferentiableAt ℝ B (t,x))
    (he : deriv (fun s => E (s,x)) t - curl (fun y => B (t,y)) x = -j)
    (hb : deriv (fun s => B (s,x)) t + curl (fun y => E (t,y)) x = 0) :
    deriv (fun s => (‖E (s,x)‖^2+‖B (s,x)‖^2)/2) t +
      divergence (fun y => cross (E (t,y)) (B (t,y))) x = -dot (E (t,x)) j := by
  have heT : DifferentiableAt ℝ (fun s => E (s,x)) t :=
    hE.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hbT : DifferentiableAt ℝ (fun s => B (s,x)) t :=
    hB.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have heX : DifferentiableAt ℝ (fun y => E (t,y)) x :=
    hE.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hbX : DifferentiableAt ℝ (fun y => B (t,y)) x :=
    hB.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  rw [(hasDerivAt_field_energy heT.hasDerivAt hbT.hasDerivAt).deriv,
    divergence_cross heX hbX]
  have he' : deriv (fun s => E (s,x)) t = curl (fun y => B (t,y)) x-j := by
    apply sub_eq_iff_eq_add.mp at he
    simpa only [sub_eq_add_neg, add_comm] using he
  have hb' : deriv (fun s => B (s,x)) t = -curl (fun y => E (t,y)) x :=
    eq_neg_of_add_eq_zero_left hb
  rw [he', hb']
  simp only [dot, PiLp.sub_apply, PiLp.neg_apply, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

end RVM
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology



lemma integral_mul_spatialPartial {F g : Vec → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i : Fin 3) :
    (∫ v, F v * spatialPartial g v i) =
      -(∫ v, spatialPartial F v i * g v) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hF.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x



lemma contDiff_lorentz (E B : Vec) {k : ℕ∞ω} :
    ContDiff ℝ k (fun v => E+cross (velocity v) B) := by
  exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))

lemma divergence_lorentz (v E B : Vec) :
    divergence (fun w => E+cross (velocity w) B) v = 0 := by
  have hh (i : Fin 3) : spatialPartial (fun w => (E+cross (velocity w) B) i) v i =
      spatialPartial (fun w => cross (velocity w) B i) v i := by
    simp only [PiLp.add_apply, spatialPartial]
    rw [fderiv_const_add]
  simpa only [divergence, hh] using divergence_magnetic_force v B



lemma hasFDerivAt_integral_uniform_support
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    HasFDerivAt (fun x => ∫ v : Vec, F (x,v))
      ((∫ v : Vec, fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p := by
  have h := hasFDerivAt_convolution_right_with_param
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (g := fun x v => F (x,v)) hU hK (fun x v hx hv => hzero x hx v hv)
    (locallyIntegrable_const (1 : ℝ)) hF (p,0) hp
  have hi : HasFDerivAt (fun x : H => (x,(0 : Vec)))
      (ContinuousLinearMap.inl ℝ H Vec) p := by
    convert (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : Vec) p) using 1 <;> rfl
  have hc := h.comp p hi
  have hls : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W) 1 =
      ContinuousLinearMap.id ℝ W := by ext w; simp
  change HasFDerivAt (fun x => convolution (fun _ => (1 : ℝ)) (fun v => F (x,v))
    (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
    ((convolution (fun _ => (1 : ℝ)) (fun v => fderiv ℝ F (p,v))
      (ContinuousLinearMap.precompR (H × Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
      (ContinuousLinearMap.inl ℝ H Vec)) p at hc
  simp only [convolution_def, zero_sub, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply, hls,
    ContinuousLinearMap.id_comp] at hc
  have hn (x : H) : (∫ v : Vec, F (x,-v)) = ∫ v : Vec, F (x,v) :=
    integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  have hn' : (∫ v : Vec, fderiv ℝ F (p,-v)) = ∫ v : Vec, fderiv ℝ F (p,v) :=
    integral_neg_eq_self (fun v : Vec => fderiv ℝ F (p,v)) volume
  simpa only [hn, hn'] using hc

lemma compactSupport_of_zero_off {W : Type*} [Zero W]
    {K : Set Vec} {g : Vec → W} (hK : IsCompact K)
    (hz : ∀ v ∉ K, g v = 0) : HasCompactSupport g := by
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro v hv
  by_contra hn
  exact hv (hz v hn)

lemma compactSupport_param_fderiv
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    HasCompactSupport (fun v : Vec => fderiv ℝ F (p,v)) := by
  apply compactSupport_of_zero_off hK
  intro v hv
  have hn : U ×ˢ Kᶜ ∈ 𝓝 (p,v) :=
    (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
  have hz : F =ᶠ[𝓝 (p,v)] (fun _ => 0) := by
    filter_upwards [hn] with y hy
    exact hzero y.1 hy.1 y.2 hy.2
  simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜 := ℝ)

lemma integrable_param_fderiv
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    Integrable (fun v : Vec => fderiv ℝ F (p,v)) := by
  have hc : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hp, mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (compactSupport_param_fderiv hU hK hp hzero)

lemma fderiv_integral_uniform_support_apply
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W} {p : H}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H) :
    fderiv ℝ (fun x => ∫ v : Vec, F (x,v)) p b =
      ∫ v : Vec, fderiv ℝ F (p,v) (b,0) := by
  rw [(hasFDerivAt_integral_uniform_support hU hK hp hF hzero).fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using
    (ContinuousLinearMap.integral_apply (integrable_param_fderiv hU hK hp hF hzero) (b,0))

lemma fderiv_weighted_param {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H × Vec → ℝ} {w : Vec → ℝ} {p : H} {v : Vec}
    (hF : DifferentiableAt ℝ F (p,v)) (hw : DifferentiableAt ℝ w v) (b : H) :
    fderiv ℝ (fun z : H × Vec => w z.2 * F z) (p,v) (b,0) =
      w v * fderiv ℝ F (p,v) (b,0) := by
  have hdw := hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜 := ℝ) (p := (p,v)))
  have he := congrArg (fun L : (H × Vec) →L[ℝ] ℝ => L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun z : H × Vec => w z.2 * F z) (p,v) (b,0) =
    w v * fderiv ℝ F (p,v) (b,0) + F (p,v) * fderiv ℝ w v 0 at he
  simpa only [map_zero, mul_zero, add_zero] using he

lemma fderiv_weighted_integral_uniform_support_apply
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {K : Set Vec} {F : H × Vec → ℝ} {p : H} {w : Vec → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw : ContDiff ℝ 1 w)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H) :
    fderiv ℝ (fun x => ∫ v : Vec, w v * F (x,v)) p b =
      ∫ v : Vec, w v * fderiv ℝ F (p,v) (b,0) := by
  have hG : ContDiffOn ℝ 1 (fun z : H × Vec => w z.2 * F z) (U ×ˢ univ) :=
    (hw.comp contDiff_snd).contDiffOn.mul hF
  rw [fderiv_integral_uniform_support_apply hU hK hp hG
    (fun x hx v hv => by simp only [hzero x hx v hv, mul_zero])]
  apply integral_congr_ae
  filter_upwards [] with v
  exact fderiv_weighted_param
    (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
    (hw.differentiable (by simp) v) b

lemma clm_spacetime_velocity_split (L : ((ℝ × Vec) × Vec) →L[ℝ] ℝ)
    (u K : Vec) :
    L ((1,u),K) = L ((1,0),0) +
      ∑ i : Fin 3, u i * L ((0,basis i),0) +
      ∑ i : Fin 3, K i * L ((0,0),basis i) := by
  let A : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    ((0 : Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)).prod 0
  let B : Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
    (0 : Vec →L[ℝ] (ℝ × Vec)).prod (ContinuousLinearMap.id ℝ Vec)
  have hu := clm_sum_basis (L.comp A) u
  have hK := clm_sum_basis (L.comp B) K
  change L ((0,u),0) = ∑ i : Fin 3, u i * L ((0,basis i),0) at hu
  change L ((0,0),K) = ∑ i : Fin 3, K i * L ((0,0),basis i) at hK
  rw [← hu, ← hK, ← map_add, ← map_add]
  congr 1
  ext <;> simp

lemma fderiv_velocity_slice {F : (ℝ × Vec) × Vec → ℝ} {p : ℝ × Vec} {v : Vec}
    (hF : DifferentiableAt ℝ F (p,v)) (b : Vec) :
    fderiv ℝ (fun w => F (p,w)) v b = fderiv ℝ F (p,v) ((0,0),b) := by
  have he := hF.hasFDerivAt.comp v
    ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L b) he.fderiv

lemma integrable_param_fderiv_apply_weight
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {K : Set Vec} {F : H × Vec → ℝ} {p : H} {w : Vec → ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw : Continuous w)
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) (b : H × Vec) :
    Integrable (fun v => w v * fderiv ℝ F (p,v) b) := by
  have hc : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
    (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨hp, mem_univ _⟩)
  apply (hw.mul (hc.clm_apply continuous_const)).integrable_of_hasCompactSupport
  apply (compactSupport_param_fderiv hU hK hp hzero).comp_left
    (g := fun L : (H × Vec) →L[ℝ] ℝ => L b) (by simp) |>.mul_left



def particleBySpacetime (f : Particle) : (ℝ × Vec) × Vec → ℝ :=
  fun z => f (z.1.1,z.1.2,z.2)

lemma contDiff_reassociate {k : ℕ∞ω} :
    ContDiff ℝ k (fun z : (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)

lemma particle_spacetime_local_data {s : Solution} {t : ℝ} (x : Vec)
    (hf : ContDiffOn ℝ 1 s.f particleHalfSpace)
    (hc : CompactOnFiniteHorizons s) (ht : 0 < t) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ 1 (particleBySpacetime s.f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime s.f (p,v) = 0 := by
  obtain ⟨K₀,hK₀,hzero⟩ := hc (t+1) (by linarith)
  let U : Set (ℝ × Vec) := {p | p.1 ∈ Ioo 0 (t+1)}
  refine ⟨U, Prod.snd '' K₀, isOpen_Ioo.preimage continuous_fst,
    hK₀.image continuous_snd, ⟨ht,by linarith⟩, ?_, ?_⟩
  · exact hf.comp contDiff_reassociate.contDiffOn (fun z hz => le_of_lt hz.1.1)
  · intro p hp v hv
    change s.f (p.1,p.2,v) = 0
    by_contra hn
    have hh : (p.2,v) ∈ tsupport (fun z => s.f (p.1,z)) := subset_tsupport _ hn
    have hm := hzero p.1 ⟨le_of_lt hp.1, le_of_lt hp.2⟩ hh
    exact hv ⟨(p.2,v),hm,rfl⟩

lemma fderiv_particleBySpacetime {f : Particle} {t : ℝ} {x v u K : Vec}
    (hf : DifferentiableAt ℝ f (t,x,v)) :
    fderiv ℝ (particleBySpacetime f) ((t,x),v) ((1,u),K) =
      fderiv ℝ f (t,x,v) (1,u,K) := by
  let A : ((ℝ × Vec) × Vec) →L[ℝ] (ℝ × Phase) :=
    ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
      (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
      (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
        (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × Vec) Vec))
  have hA : HasFDerivAt (fun z : (ℝ × Vec) × Vec => (z.1.1,z.1.2,z.2)) A
      ((t,x),v) :=
    hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
  have he := congrArg (fun L : ((ℝ × Vec) × Vec) →L[ℝ] ℝ => L ((1,u),K))
    (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
  exact he



lemma contDiffOn_integral_uniform_support
    {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {n : ℕ∞} {U : Set H} {K : Set Vec} {F : H × Vec → W}
    (hU : IsOpen U) (hK : IsCompact K)
    (hF : ContDiffOn ℝ n F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    ContDiffOn ℝ n (fun x => ∫ v : Vec, F (x,v)) U := by
  have h := contDiffOn_convolution_right_with_param_comp
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _ : H => (0 : Vec)) contDiffOn_const (g := fun x v => F (x,v))
    hU hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1 : ℝ)) hF
  have hn (x : H) : convolution (fun _ : Vec => (1 : ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v : Vec, F (x,v) := by
    simp only [convolution_def, zero_sub, ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  simpa only [hn] using h








end RVM
end

end OAI

end

section

namespace OAI

noncomputable section

section
open MeasureTheory Set
open scoped ContDiff

namespace RVM
open scoped Topology

lemma deriv_time_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ × Vec → W} {t : ℝ} {x : Vec} (hG : DifferentiableAt ℝ G (t,x)) :
    deriv (fun r => G (r,x)) t = fderiv ℝ G (t,x) (1,0) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

lemma spatialPartial_time_slice {G : ℝ × Vec → ℝ} {t : ℝ} {x : Vec}
    (hG : DifferentiableAt ℝ G (t,x)) (i : Fin 3) :
    spatialPartial (fun y => G (t,y)) x i = fderiv ℝ G (t,x) (0,basis i) := by
  exact congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i))
    (hG.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv



lemma field_differentiableAt_positive {F : Field}
    (hF : ContDiffOn ℝ 1 F fieldHalfSpace) {t : ℝ} (ht : 0 < t) (x : Vec) :
    DifferentiableAt ℝ F (t,x) := by
  apply (hF.contDiffAt _).differentiableAt (by simp)
  apply Filter.mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)
  intro z hz
  change 0 ≤ z.1
  exact le_of_lt hz

lemma divergence_add {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y => F y+G y) x = divergence F x + divergence G x := by
  have hf (i : Fin 3) : DifferentiableAt ℝ (fun y => F y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF
  have hg (i : Fin 3) : DifferentiableAt ℝ (fun y => G y i) x :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG
  have ha (i : Fin 3) := congrArg (fun L : Vec →L[ℝ] ℝ => L (basis i))
    (fderiv_add (hf i) (hg i))
  change ∀ i : Fin 3, fderiv ℝ (fun y => F y i + G y i) x (basis i) =
    fderiv ℝ (fun y => F y i) x (basis i) + fderiv ℝ (fun y => G y i) x (basis i) at ha
  simp only [divergence, PiLp.add_apply, spatialPartial, ha, Finset.sum_add_distrib]







lemma continuousOn_integral_uniform_support
    {H W : Type*} [TopologicalSpace H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {U : Set H} {K : Set Vec} {F : H × Vec → W}
    (hK : IsCompact K) (hF : ContinuousOn F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    ContinuousOn (fun x => ∫ v : Vec, F (x,v)) U := by
  have h := continuousOn_convolution_right_with_param_comp
    (μ := (volume : Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)
    (v := fun _ : H => (0 : Vec)) continuousOn_const (g := fun x v => F (x,v))
    hK (fun x v hx hv => hzero x hx v hv) (locallyIntegrable_const (1 : ℝ)) hF
  have hn (x : H) : convolution (fun _ : Vec => (1 : ℝ)) (fun v => F (x,v))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume 0 = ∫ v : Vec, F (x,v) := by
    simp only [convolution_def, zero_sub, ContinuousLinearMap.lsmul_apply, one_smul]
    exact integral_neg_eq_self (fun v : Vec => F (x,v)) volume
  simpa only [hn] using h

lemma TimeContinuousL2.memLp {F : Field} (hF : TimeContinuousL2 F)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (fun x => F (t,x)) 2 volume := by
  obtain ⟨F₂,hc,heq⟩ := hF
  exact (Lp.memLp (F₂ t)).ae_eq (heq t ht)

lemma TimeContinuousL2.integrable_norm_sq {F : Field} (hF : TimeContinuousL2 F)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x => ‖F (t,x)‖^2) := by
  have hm := hF.memLp ht
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

lemma TimeContinuousL2.continuous_integral_norm_sq {F : Field} (hF : TimeContinuousL2 F) :
    ContinuousOn (fun t => ∫ x : Vec, ‖F (t,x)‖^2) (Ici 0) := by
  obtain ⟨F₂,hc,heq⟩ := hF
  have hh : ∀ t ∈ Ici (0:ℝ), (∫ x : Vec, ‖F (t,x)‖^2) = ‖F₂ t‖^2 := by
    intro t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [heq t ht] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  exact (hc.norm.pow 2).congr (fun t ht => hh t ht)








lemma integral_mul_divergence {F : Vec → Vec} {g : Vec → ℝ}
    (hF : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ x, g x * divergence F x) = -(∫ x, fderiv ℝ g x (F x)) := by
  have hFi (i : Fin 3) : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  have hI (i : Fin 3) : Integrable (fun x => g x * spatialPartial (fun y => F y i) x i) :=
    (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hJ (i : Fin 3) : Integrable (fun x => F x i * spatialPartial g x i) :=
    ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i)).mul_left
  simp only [divergence, Finset.mul_sum]
  conv_rhs => enter [1,2,x]; rw [clm_sum_basis]
  change (∫ x, ∑ i : Fin 3, g x * spatialPartial (fun y => F y i) x i) =
    -(∫ x, ∑ i : Fin 3, F x i * spatialPartial g x i)
  rw [integral_finsetSum _ (fun i _ => hI i), integral_finsetSum _ (fun i _ => hJ i)]
  simp_rw [mul_comm (g _) (spatialPartial _ _ _)]
  have he (i : Fin 3) : (∫ x, spatialPartial (fun y => F y i) x i * g x) =
      -(∫ x, F x i * spatialPartial g x i) := by
    have hh := integral_mul_spatialPartial (hFi i) hg hc i
    linarith
  simp only [he, Finset.sum_neg_distrib]






def energyBump : ContDiffBump (0 : Vec) := ⟨1,2,by norm_num,by norm_num⟩
def energyCutoff (n : ℕ) (x : Vec) : ℝ := energyBump (((n:ℝ)+1)⁻¹ • x)

lemma energyCutoff_smooth (n : ℕ) : ContDiff ℝ 1 (energyCutoff n) :=
  energyBump.contDiff.comp ((contDiff_const : ContDiff ℝ 1 (fun _ : Vec => ((n:ℝ)+1)⁻¹)).smul
    (contDiff_id : ContDiff ℝ 1 (fun x : Vec => x)))

lemma energyCutoff_compact (n : ℕ) : HasCompactSupport (energyCutoff n) := by
  apply compactSupport_of_zero_off (isCompact_closedBall (0:Vec) (2*((n:ℝ)+1)))
  intro x hx
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hnX : 2 * ((n:ℝ)+1) < ‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
  have hnx : (((n:ℝ)+1)⁻¹ • x) ∉ Function.support energyBump := by
    rw [energyBump.support_eq]
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), energyBump]
    have hh : 2 < ((n:ℝ)+1)⁻¹ * ‖x‖ := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hn]
      exact hnX
    exact not_lt.mpr hh.le
  exact Function.notMem_support.mp hnx

lemma energyCutoff_bounds (n : ℕ) (x : Vec) : 0 ≤ energyCutoff n x ∧ energyCutoff n x ≤ 1 :=
  ⟨energyBump.nonneg,energyBump.le_one⟩

lemma energyCutoff_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ∀ x : Vec, ‖fderiv ℝ (energyCutoff n) x‖ ≤ C / ((n:ℝ)+1) := by
  have hd : ContDiff ℝ 1 (energyBump : Vec → ℝ) := energyBump.contDiff
  obtain ⟨C,hC⟩ := (hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (energyBump.hasCompactSupport.fderiv ℝ)
  have hCp : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C,hCp,?_⟩
  intro n x
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hh := (hd.differentiable (by simp) (((n:ℝ)+1)⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (((n:ℝ)+1)⁻¹))
  have heq := hh.fderiv
  change fderiv ℝ (energyCutoff n) x = _ at heq
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (energyBump : Vec → ℝ) (((n:ℝ)+1)⁻¹ • x)‖ *
        ‖((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ Vec‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (energyBump : Vec → ℝ) (((n:ℝ)+1)⁻¹ • x)‖ * ((n:ℝ)+1)⁻¹ := by
      simp [norm_smul, abs_of_pos hn]
    _ ≤ C * ((n:ℝ)+1)⁻¹ := mul_le_mul_of_nonneg_right (hC _) (inv_pos.mpr hn).le
    _ = _ := div_eq_mul_inv _ _ |>.symm

lemma energyCutoff_tendsto (x : Vec) : Filter.Tendsto (fun n => energyCutoff n x) Filter.atTop (𝓝 1) := by
  have hi : Filter.Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) Filter.atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hzero : energyBump (0:Vec) = 1 := energyBump.one_of_mem_closedBall (by simp [energyBump])
  simpa only [energyCutoff, zero_smul,hzero,Function.comp_def] using! energyBump.continuous.continuousAt.tendsto.comp (hi.smul_const x)

lemma energyCutoff_integral_tendsto {F : Vec → ℝ} (hF : Integrable F) :
    Filter.Tendsto (fun n => ∫ x : Vec, energyCutoff n x * F x) Filter.atTop (𝓝 (∫ x : Vec, F x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
  · intro n
    exact (energyCutoff_smooth n).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact hF.norm
  · intro n
    filter_upwards [] with x
    rw [norm_mul, Real.norm_of_nonneg (energyCutoff_bounds n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (energyCutoff_bounds n x).2
  · filter_upwards [] with x
    simpa only [one_mul] using (energyCutoff_tendsto x).mul_const (F x)


end RVM

end

open Filter Set
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace RVM

lemma scalar_gronwall_interior {f : ℝ → ℝ} {K ε T : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioo 0 T, deriv f t ≤ K*f t+ε) :
    f T ≤ ε*T*Real.exp (K*T) := by
  rcases eq_or_lt_of_le hT with he | ht
  · subst T; simp [h0]
  let g : ℝ → ℝ := fun t => f t * Real.exp (-K*t)
  have hgc : ContinuousOn g (Icc 0 T) := hc.mul (by fun_prop)
  have hgd (t : ℝ) (htt : t ∈ Ioo 0 T) :
      HasDerivAt g ((deriv f t-K*f t)*Real.exp (-K*t)) t := by
    convert (hd t htt).hasDerivAt.mul (((hasDerivAt_id t).const_mul (-K)).exp) using 1 <;> try rfl
    simp only [id_eq]
    ring
  obtain ⟨c,hc',heq⟩ := exists_deriv_eq_slope g ht hgc
    (fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt)
  have he' : Real.exp (-K*c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hc'.1])
  have hg' : deriv g c ≤ ε := by
    rw [(hgd c hc').deriv]
    calc
      _ ≤ ε*Real.exp (-K*c) := mul_le_mul_of_nonneg_right (by linarith [hb c hc']) (Real.exp_pos _).le
      _ ≤ ε := mul_le_of_le_one_right hε he'
  rw [heq,sub_zero,show g 0=0 by simp [g,h0],sub_zero] at hg'
  have hlast := (div_le_iff₀ ht).mp hg'
  have hx := mul_le_mul_of_nonneg_right hlast (Real.exp_pos (K*T)).le
  simpa only [g,mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one] using hx

lemma weighted_density_hasDerivAt
    {e : ℝ × Vec → ℝ} {g : Vec → ℝ} {t : ℝ}
    (he : ContDiffOn ℝ 1 e (Ioi 0 ×ˢ (univ : Set Vec)))
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x : Vec, g x*e (r,x))
      (∫ x : Vec, g x*fderiv ℝ e (t,x) (1,0)) t := by
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × Vec => g p.2*e p)
      (Ioi 0 ×ˢ (univ : Set Vec)) := (hg.comp contDiff_snd).contDiffOn.mul he
  have hz : ∀ r ∈ Ioi (0:ℝ), ∀ x ∉ tsupport g, g x*e (r,x)=0 := by
    intro r _ x hx
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  have hi := fderiv_integral_uniform_support_apply isOpen_Ioi hc ht hF hz (1:ℝ)
  have hd := hasFDerivAt_integral_uniform_support isOpen_Ioi hc ht hF hz
  have heq (x : Vec) : fderiv ℝ (fun p : ℝ × Vec => g p.2*e p) (t,x) (1,0) =
      g x*fderiv ℝ e (t,x) (1,0) := by
    have he' := he.contDiffAt (x := (t,x)) ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
    have heT : DifferentiableAt ℝ (fun r => e (r,x)) t :=
      DifferentiableAt.comp t (f := fun r : ℝ => (r,x)) (g := e)
        (he'.differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x))
    have hgT := heT.hasDerivAt.const_mul (g x)
    have hf := hF.contDiffAt (x := (t,x)) ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
    rw [← deriv_time_slice (hf.differentiableAt (by simp)), hgT.deriv,
      deriv_time_slice (he'.differentiableAt (by simp))]
  have hid : deriv (fun r => ∫ x : Vec, g x*e (r,x)) t =
      ∫ x : Vec, g x*fderiv ℝ e (t,x) (1,0) := by
    change fderiv ℝ (fun r => ∫ x : Vec, g x*e (r,x)) t 1 = _
    rw [hi]
    simp only [heq]
  exact hid ▸ hd.differentiableAt.hasDerivAt

lemma continuous_divergence {F : Vec → Vec} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  unfold divergence spatialPartial
  apply continuous_finsetSum
  intro i _
  have hi : ContDiff ℝ 1 (fun x => F x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp hF
  exact (hi.continuous_fderiv (by simp)).clm_apply continuous_const

lemma weighted_density_deriv_le
    {e : ℝ × Vec → ℝ} {F : ℝ × Vec → Vec} {g : Vec → ℝ} {t K C : ℝ}
    (he : ContDiffOn ℝ 1 e (Ioi 0 ×ˢ (univ : Set Vec)))
    (hF : ContDiffOn ℝ 1 F (Ioi 0 ×ˢ (univ : Set Vec)))
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (ht : 0 < t)
    (hg0 : ∀ x, 0 ≤ g x) (hC : 0 ≤ C) (hgb : ∀ x, ‖fderiv ℝ g x‖ ≤ C)
    (heI : Integrable (fun x : Vec => e (t,x)))
    (hflux : ∀ x : Vec, ‖F (t,x)‖ ≤ e (t,x))
    (hineq : ∀ x : Vec, fderiv ℝ e (t,x) (1,0) + divergence (fun y => F (t,y)) x ≤ K*e (t,x)) :
    deriv (fun r => ∫ x : Vec, g x*e (r,x)) t ≤
      K*(∫ x : Vec, g x*e (t,x))+C*(∫ x : Vec, e (t,x)) := by
  have hes : Continuous (fun x : Vec => e (t,x)) := he.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  have hfs : ContDiff ℝ 1 (fun x : Vec => F (t,x)) := by
    apply contDiffOn_univ.mp
    exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩)
  have hedc : Continuous (fun x : Vec => fderiv ℝ e (t,x) (1,0)) :=
    ((he.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)).clm_apply continuous_const
  have hi₁ : Integrable (fun x : Vec => g x*fderiv ℝ e (t,x) (1,0)) :=
    (hg.continuous.mul hedc).integrable_of_hasCompactSupport hc.mul_right
  have hi₂ : Integrable (fun x : Vec => g x*e (t,x)) :=
    (hg.continuous.mul hes).integrable_of_hasCompactSupport hc.mul_right
  have hi₃ : Integrable (fun x : Vec => g x*divergence (fun y => F (t,y)) x) :=
    (hg.continuous.mul (continuous_divergence hfs)).integrable_of_hasCompactSupport hc.mul_right
  have hi₄ : Integrable (fun x : Vec => fderiv ℝ g x (F (t,x))) :=
    ((hg.continuous_fderiv (by simp)).clm_apply hfs.continuous).integrable_of_hasCompactSupport
      (compactSupport_of_zero_off (hc.fderiv ℝ) (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx, zero_apply]))
  rw [(weighted_density_hasDerivAt he hg hc ht).deriv]
  calc
    _ ≤ ∫ x : Vec, K*(g x*e (t,x))-g x*divergence (fun y => F (t,y)) x := by
      apply integral_mono hi₁ ((hi₂.const_mul K).sub hi₃)
      intro x
      change g x * fderiv ℝ e (t,x) (1,0) ≤ K*(g x*e (t,x))-g x*divergence (fun y => F (t,y)) x
      nlinarith [mul_le_mul_of_nonneg_left (hineq x) (hg0 x)]
    _ = K*(∫ x : Vec, g x*e (t,x))+(∫ x : Vec, fderiv ℝ g x (F (t,x))) := by
      rw [integral_sub (hi₂.const_mul K) hi₃, integral_const_mul, integral_mul_divergence hfs hg hc]
      ring
    _ ≤ _ := by
      apply add_le_add_right
      calc
        _ ≤ ∫ x : Vec, C*e (t,x) := by
          apply integral_mono hi₄ (heI.const_mul C)
          intro x
          exact (le_abs_self _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hgb x) (hflux x) (norm_nonneg _) hC))
        _ = _ := integral_const_mul _ _

theorem local_energy_inequality_vanishes
    {e : ℝ × Vec → ℝ} {F : ℝ × Vec → Vec} {K T : ℝ}
    (hK : 0 ≤ K) (hT : 0 ≤ T)
    (he : ContDiffOn ℝ 1 e (Ioi 0 ×ˢ (univ : Set Vec)))
    (hF : ContDiffOn ℝ 1 F (Ioi 0 ×ˢ (univ : Set Vec)))
    (hec : ContinuousOn e (Icc 0 T ×ˢ (univ : Set Vec)))
    (he0 : ∀ t ∈ Icc 0 T, ∀ x : Vec, 0 ≤ e (t,x))
    (heI : ∀ t ∈ Icc 0 T, Integrable (fun x : Vec => e (t,x)))
    (hcont : ContinuousOn (fun t => ∫ x : Vec, e (t,x)) (Icc 0 T))
    (hflux : ∀ t ∈ Ioo 0 T, ∀ x : Vec, ‖F (t,x)‖ ≤ e (t,x))
    (hineq : ∀ t ∈ Ioo 0 T, ∀ x : Vec,
      fderiv ℝ e (t,x) (1,0)+divergence (fun y => F (t,y)) x ≤ K*e (t,x))
    (hinit : ∀ x : Vec, e (0,x)=0) :
    ∀ x : Vec, e (T,x)=0 := by
  obtain ⟨C,hC,hCb⟩ := energyCutoff_deriv_bound
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) T)).bddAbove_image hcont
  have hB' : ∀ t ∈ Icc 0 T, (∫ x : Vec, e (t,x)) ≤ B := fun t ht => hB ⟨t,ht,rfl⟩
  have hBn : 0 ≤ B := by
    have ht0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
    exact (integral_nonneg (he0 0 ht0)).trans (hB' 0 ht0)
  have hbound (n : ℕ) : (∫ x : Vec, energyCutoff n x*e (T,x)) ≤
      ((C/((n:ℝ)+1))*B)*T*Real.exp (K*T) := by
    let f : ℝ → ℝ := fun t => ∫ x : Vec, energyCutoff n x*e (t,x)
    have hfc : ContinuousOn f (Icc 0 T) := by
      apply continuousOn_integral_uniform_support (energyCutoff_compact n)
        (((energyCutoff_smooth n).continuous.comp continuous_snd).continuousOn.mul hec)
      intro t _ x hx
      change energyCutoff n x * e (t,x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    apply scalar_gronwall_interior hK (mul_nonneg (div_nonneg hC (by positivity)) hBn) hT hfc
    · simp only [f,hinit,mul_zero,integral_zero]
    · intro t ht
      exact (weighted_density_hasDerivAt he (energyCutoff_smooth n) (energyCutoff_compact n) ht.1).differentiableAt
    · intro t ht
      have hder := weighted_density_deriv_le he hF (energyCutoff_smooth n)
        (energyCutoff_compact n) ht.1 (fun x => (energyCutoff_bounds n x).1)
        (div_nonneg hC (by positivity)) (hCb n) (heI t ⟨ht.1.le,ht.2.le⟩)
        (hflux t ht) (hineq t ht)
      exact hder.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hB' t ⟨ht.1.le,ht.2.le⟩) (div_nonneg hC (by positivity))) _)
  have hl := energyCutoff_integral_tendsto (heI T ⟨hT,le_rfl⟩)
  have hr : Tendsto (fun n : ℕ => ((C/((n:ℝ)+1))*B)*T*Real.exp (K*T)) atTop (nhds 0) := by
    have hi : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [div_eq_mul_inv,mul_zero,zero_mul] using (((hi.const_mul C).mul_const B).mul_const T).mul_const (Real.exp (K*T))
  have hz : (∫ x : Vec, e (T,x))=0 := le_antisymm
    (le_of_tendsto_of_tendsto' hl hr hbound) (integral_nonneg (he0 T ⟨hT,le_rfl⟩))
  have hae := (integral_eq_zero_iff_of_nonneg (he0 T ⟨hT,le_rfl⟩) (heI T ⟨hT,le_rfl⟩)).mp hz
  have hes : Continuous (fun x : Vec => e (T,x)) := hec.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨⟨hT,le_rfl⟩,mem_univ _⟩)
  exact fun x => congrFun (Measure.eq_of_ae_eq (μ := volume) hae hes continuous_const) x

def RegularParticle (f : Particle) : Prop :=
  ContDiffOn ℝ 1 f particleHalfSpace ∧
    CompactOnFiniteHorizons ⟨f,0,0⟩


lemma RegularParticle.local_data {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0 < t) (x : Vec) :
    ∃ (U : Set (ℝ × Vec)) (K : Set Vec),
      IsOpen U ∧ IsCompact K ∧ (t,x) ∈ U ∧
      ContDiffOn ℝ 1 (particleBySpacetime f) (U ×ˢ univ) ∧
      ∀ p ∈ U, ∀ v ∉ K, particleBySpacetime f (p,v) = 0 :=
  particle_spacetime_local_data (s := ⟨f,0,0⟩) x hf.1 hf.2 ht

lemma RegularParticle.slice {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    ContDiff ℝ 1 (fun v : Vec => f (t,x,v)) ∧ HasCompactSupport (fun v : Vec => f (t,x,v)) := by
  constructor
  · apply contDiffOn_univ.mp
    exact hf.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (fun _ _ => ht)
  · obtain ⟨K,hK,hz⟩ := hf.2 t ht
    apply compactSupport_of_zero_off (hK.image continuous_snd)
    intro v hv
    by_contra hn
    exact hv ⟨(x,v),hz t ⟨ht,le_rfl⟩ (subset_tsupport _ hn),rfl⟩

def particleMoment {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Particle) (w : Vec → W) (p : ℝ × Vec) : W :=
  ∫ v : Vec, f (p.1,p.2,v) • w v

lemma RegularParticle.moment_integrable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) :
    Integrable (fun v : Vec => f (t,x,v) • w v) := by
  obtain ⟨hs,hc⟩ := hf.slice ht x
  exact (hs.continuous.smul hw).integrable_of_hasCompactSupport hc.smul_right

lemma RegularParticle.moment_regular {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {f : Particle} (hf : RegularParticle f)
    {w : Vec → W} (hw : ContDiff ℝ 1 w) :
    ContDiffOn ℝ 1 (particleMoment f w) (Ioi 0 ×ˢ (univ : Set Vec)) := by
  intro p hp
  obtain ⟨U,K,hU,hK,hp',hF,hzero⟩ := hf.local_data hp.1 p.2
  have hs := contDiffOn_integral_uniform_support (n := 1) hU hK
    (hF.smul (hw.comp contDiff_snd).contDiffOn)
    (fun p hp v hv => by
      change particleBySpacetime f (p,v) • w v = 0
      rw [hzero p hp v hv,zero_smul])
  exact (hs.contDiffAt (hU.mem_nhds hp')).contDiffWithinAt

lemma RegularParticle.moment_continuous_slab {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (particleMoment f w) (Icc 0 T ×ˢ (univ : Set Vec)) := by
  obtain ⟨K,hK,hzero⟩ := hf.2 T hT
  change ContinuousOn (fun p : ℝ × Vec => ∫ v : Vec, f (p.1,p.2,v) • w v) _
  apply continuousOn_integral_uniform_support
    (F := fun z : (ℝ × Vec) × Vec => f (z.1.1,z.1.2,z.2) • w z.2) (hK.image continuous_snd)
  · apply ContinuousOn.smul ?_ (hw.comp continuous_snd).continuousOn
    exact hf.1.continuousOn.comp (contDiff_reassociate (k := 1)).continuous.continuousOn
      (fun z hz => hz.1.1.1)
  · intro p hp v hv
    have hz : f (p.1,p.2,v) = 0 := by
      by_contra hn
      exact hv ⟨(p.2,v),hzero p.1 hp.1 (subset_tsupport _ hn),rfl⟩
    simp only [hz,zero_smul]

lemma RegularParticle.moment_compact {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Particle} (hf : RegularParticle f) (w : Vec → W) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : Set Vec, IsCompact K ∧ ∀ t ∈ Icc 0 T, ∀ x ∉ K, particleMoment f w (t,x) = 0 := by
  obtain ⟨K,hK,hzero⟩ := hf.2 T hT
  refine ⟨Prod.fst '' K,hK.image continuous_fst,?_⟩
  intro t ht x hx
  apply integral_eq_zero_of_ae
  filter_upwards [] with v
  have hz : f (t,x,v) = 0 := by
    by_contra hn
    exact hx ⟨(x,v),hzero t ht (subset_tsupport _ hn),rfl⟩
  simp only [hz,zero_smul,Pi.zero_apply]

lemma RegularParticle.spatial_moment_integrable {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (fun x : Vec => particleMoment f w (t,x)) := by
  obtain ⟨K,hK,hz⟩ := hf.moment_compact w ht
  have hc := (hf.moment_continuous_slab hw ht).comp_continuous
    (continuous_const.prodMk continuous_id)
    (fun x : Vec => show (t,x) ∈ Icc 0 t ×ˢ (univ : Set Vec) from ⟨⟨ht,le_rfl⟩,mem_univ _⟩)
  exact hc.integrable_of_hasCompactSupport (compactSupport_of_zero_off hK (hz t ⟨ht,le_rfl⟩))

lemma RegularParticle.integrated_moment_continuous {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f : Particle} (hf : RegularParticle f) {w : Vec → W} (hw : Continuous w)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (fun t => ∫ x : Vec, particleMoment f w (t,x)) (Icc 0 T) := by
  obtain ⟨K,hK,hz⟩ := hf.moment_compact w hT
  exact continuousOn_integral_uniform_support hK (hf.moment_continuous_slab hw hT) hz

lemma RegularParticle.velocity_flux_bound {f : Particle} (hf : RegularParticle f)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) (hpos : ∀ v, 0 ≤ f (t,x,v)) :
    ‖particleMoment f velocity (t,x)‖ ≤ particleMoment f (fun _ => (1:ℝ)) (t,x) := by
  dsimp [particleMoment]
  simp only [mul_one]
  calc
    _ ≤ ∫ v : Vec, ‖f (t,x,v) • velocity v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : Vec, f (t,x,v) := by
      have hi := hf.moment_integrable (contDiff_velocity (k := 1)).continuous ht x
      have hfI : Integrable (fun v : Vec => f (t,x,v)) :=
        (hf.slice ht x).1.continuous.integrable_of_hasCompactSupport (hf.slice ht x).2
      apply integral_mono hi.norm hfI
      intro v
      change ‖f (t,x,v) • velocity v‖ ≤ f (t,x,v)
      rw [norm_smul,Real.norm_of_nonneg (hpos v)]
      exact mul_le_of_le_one_right (hpos v) (norm_velocity_lt_one v).le

lemma TimeContinuousL2.sub {E F : Field} (hE : TimeContinuousL2 E) (hF : TimeContinuousL2 F) :
    TimeContinuousL2 (E-F) := by
  obtain ⟨E₂,hEc,hEe⟩ := hE
  obtain ⟨F₂,hFc,hFe⟩ := hF
  refine ⟨E₂-F₂,hEc.sub hFc,?_⟩
  intro t ht
  filter_upwards [Lp.coeFn_sub (E₂ t) (F₂ t),hEe t ht,hFe t ht] with x hsub he hf
  exact hsub.trans (by simp only [he,hf,Pi.sub_apply])

lemma uniqueDiffOn_particleHalfSpace : UniqueDiffOn ℝ particleHalfSpace := by
  have he : particleHalfSpace = Ici (0:ℝ) ×ˢ (univ : Set Phase) := by
    ext p; simp [particleHalfSpace]
  rw [he]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

lemma RegularParticle.velocity_derivative_bound {f : Particle} (hf : RegularParticle f)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo 0 T, ∀ x v : Vec,
      ‖fderiv ℝ (fun w => f (t,x,w)) v‖ ≤ L := by
  obtain ⟨K,hK,hz⟩ := hf.2 T hT
  have hfullc := (hf.1.continuousOn_fderivWithin uniqueDiffOn_particleHalfSpace le_rfl).norm
  have hsub : Icc 0 T ×ˢ K ⊆ particleHalfSpace := fun p hp => hp.1.1
  obtain ⟨B,hB⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) T)).prod hK).bddAbove_image
    (hfullc.mono hsub)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro t ht x v
  by_cases hmem : (x,v) ∈ K
  · have hd := particle_differentiableAt_positive (s := ⟨f,0,0⟩) hf.1 ht.1 x v
    have hnhds : particleHalfSpace ∈ nhds (t,x,v) :=
      mem_of_superset ((isOpen_Ioi.preimage (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))).mem_nhds ht.1)
        (fun p hp => show p.1 ≥ 0 from le_of_lt hp)
    have hb : ‖fderiv ℝ f (t,x,v)‖ ≤ max 0 B := by
      rw [← fderivWithin_of_mem_nhds hnhds]
      exact (hB ⟨(t,x,v),⟨⟨ht.1.le,ht.2.le⟩,hmem⟩,rfl⟩).trans (le_max_right _ _)
    have hinj : HasFDerivAt (fun w : Vec => (t,x,w))
        ((0 : Vec →L[ℝ] ℝ).prod ((0 : Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v := by
      fun_prop
    have hs := hd.hasFDerivAt.comp v hinj
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 B)
    intro w
    have he : fderiv ℝ (fun w => f (t,x,w)) v w = fderiv ℝ f (t,x,v) (0,0,w) := by
      exact congrArg (fun A : Vec →L[ℝ] ℝ => A w) hs.fderiv
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ f (t,x,v)‖ * ‖((0,0,w) : ℝ × Phase)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hb (norm_nonneg w)
  · have hzero : (fun w : Vec => f (t,x,w)) =ᶠ[nhds v] (fun _ => 0) := by
      have hn := (hK.isClosed.isOpen_compl.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem
      filter_upwards [hn] with w hw
      by_contra hne
      exact hw (hz t ⟨ht.1.le,ht.2.le⟩ (subset_tsupport _ hne))
    rw [hzero.fderiv_eq (𝕜 := ℝ)]
    simp

lemma integral_lorentz_derivative_zero {g : Vec → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (E B : Vec) :
    (∫ v : Vec, fderiv ℝ g v (E + cross (velocity v) B)) = 0 := by
  have h := integral_mul_divergence (contDiff_lorentz E B) hg hc
  simp only [divergence_lorentz,mul_zero,integral_zero] at h
  linarith

lemma particle_number_balance_param
    {U : Set (ℝ × Vec)} {K : Set Vec} {F : (ℝ × Vec) × Vec → ℝ}
    {p : ℝ × Vec} (E B : Vec)
    (hU : IsOpen U) (hK : IsCompact K) (hp : p ∈ U)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ univ))
    (hzero : ∀ x ∈ U, ∀ v ∉ K, F (x,v) = 0) :
    fderiv ℝ (fun y => ∫ v : Vec, F (y,v)) p (1,0) +
      ∑ i : Fin 3, fderiv ℝ (fun y => ∫ v : Vec, velocity v i * F (y,v)) p (0,basis i) =
      ∫ v : Vec, fderiv ℝ F (p,v) ((1,velocity v), E + cross (velocity v) B) := by
  have hdiff (v : Vec) : DifferentiableAt ℝ F (p,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt (by simp)
  have hs : ContDiff ℝ 1 (fun v : Vec => F (p,v)) := by
    apply contDiffOn_univ.mp
    exact hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun v _ => ⟨hp,mem_univ v⟩)
  have hc : HasCompactSupport (fun v : Vec => F (p,v)) :=
    compactSupport_of_zero_off hK (hzero p hp)
  have hvel (i : Fin 3) : ContDiff ℝ 1 (fun v => velocity v i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_velocity
  have hint : Integrable (fun v : Vec => fderiv ℝ F (p,v) ((1,0),0)) := by
    simpa only [one_mul] using integrable_param_fderiv_apply_weight hU hK hp hF
      (continuous_const (y := (1:ℝ))) hzero (((1:ℝ),(0:Vec)),(0:Vec))
  have hint' (i : Fin 3) := integrable_param_fderiv_apply_weight hU hK hp hF
    (hvel i).continuous hzero (((0:ℝ),basis i),(0:Vec))
  have hintK : Integrable (fun v : Vec => fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) := by
    have hd : Continuous (fun v : Vec => fderiv ℝ F (p,v)) :=
      (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => ⟨hp,mem_univ _⟩)
    apply (hd.clm_apply (continuous_const.prodMk (contDiff_lorentz (k := 1) E B).continuous)).integrable_of_hasCompactSupport
    apply compactSupport_of_zero_off (compactSupport_param_fderiv hU hK hp hzero)
    intro v hv
    rw [image_eq_zero_of_notMem_tsupport hv,zero_apply]
  have hK0 : (∫ v : Vec, fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) = 0 := by
    simpa only [fderiv_velocity_slice (hdiff _)] using integral_lorentz_derivative_zero hs hc E B
  have he (v : Vec) : fderiv ℝ F (p,v) ((1,velocity v),E + cross (velocity v) B) =
      fderiv ℝ F (p,v) ((1,0),0) +
        (∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
        fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) := by
    rw [clm_spacetime_velocity_split]
    congr 1
    symm
    have h := clm_spacetime_velocity_split (fderiv ℝ F (p,v)) (0:Vec) (E + cross (velocity v) B)
    have h' : fderiv ℝ F (p,v) ((1,0),E + cross (velocity v) B) =
        fderiv ℝ F (p,v) ((1,0),0) + fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) := by
      rw [← map_add]; congr 1; ext <;> simp
    simp only [PiLp.zero_apply,zero_mul,Finset.sum_const_zero,add_zero] at h
    linarith
  rw [fderiv_integral_uniform_support_apply hU hK hp hF hzero]
  simp_rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF (hvel _) hzero]
  rw [← integral_finsetSum _ (fun i _ => hint' i), ← integral_add hint
    (integrable_finsetSum Finset.univ (fun i _ => hint' i))]
  calc
    _ = (∫ v : Vec, fderiv ℝ F (p,v) ((1,0),0) +
      ∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
       (∫ v : Vec, fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B)) := by rw [hK0,add_zero]
    _ = _ := by
      calc
        _ = ∫ v : Vec, (fderiv ℝ F (p,v) ((1,0),0) +
          ∑ i : Fin 3, velocity v i * fderiv ℝ F (p,v) ((0,basis i),0)) +
            fderiv ℝ F (p,v) ((0,0),E + cross (velocity v) B) :=
          (integral_add (hint.add (integrable_finsetSum Finset.univ (fun i _ => hint' i))) hintK).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with v
          exact (he v).symm

lemma fderiv_square_half {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : H → ℝ} {p b : H} (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun z => (g z)^2/2) p b = g p * fderiv ℝ g p b := by
  have h := (hg.hasFDerivAt.pow 2).mul_const (2:ℝ)⁻¹
  simp only [div_eq_mul_inv]
  rw [h.fderiv]
  simp only [smul_apply,smul_eq_mul]
  norm_num
  ring

def squareDifference (s₁ s₂ : Solution) : Particle :=
  fun z => (s₁.f z-s₂.f z)^2/2




end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

section
open MeasureTheory Set
open scoped ContDiff
open Filter Set
open scoped Topology
open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace RVM



lemma particleMoment_one (f : Particle) (p : ℝ × Vec) :
    particleMoment f (fun _ => (1:ℝ)) p = ∫ v : Vec, f (p.1,p.2,v) := by
  simp [particleMoment]

lemma RegularParticle.moment_component {f : Particle} (hf : RegularParticle f)
    {w : Vec → Vec} (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t) (x : Vec) (i : Fin 3) :
    particleMoment f w (t,x) i = ∫ v : Vec, w v i * f (t,x,v) := by
  have hi := hf.moment_integrable hw ht x
  have he := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).integral_comp_comm hi
  simpa [particleMoment,mul_comm] using he.symm


lemma curl_sub {F G : Vec → Vec} {x : Vec}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    curl (F-G) x = curl F x - curl G x := by
  have h (i : Fin 3) : fderiv ℝ (fun y => F y i-G y i) x =
      fderiv ℝ (fun y => F y i) x - fderiv ℝ (fun y => G y i) x := by
    exact fderiv_sub
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hF)
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp x hG)
  ext i
  fin_cases i <;> simp [curl,spatialPartial,h] <;> ring


















end RVM

end

open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM














end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI

/-! The multispecies relativistic Vlasov–Maxwell system on three-dimensional Euclidean space. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace RVMS

abbrev Vec := EuclideanSpace ℝ (Fin 3)
abbrev Phase := Vec × Vec
abbrev Particle := ℝ × Phase → ℝ
abbrev Field := ℝ × Vec → Vec

def q (v : Vec) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)
def velocity (v : Vec) : Vec := (q v)⁻¹ • v

def basis (i : Fin 3) : Vec := WithLp.toLp 2 (Pi.single i (1 : ℝ))
def dot (a b : Vec) : ℝ := ∑ i : Fin 3, a i * b i
def cross (a b : Vec) : Vec := WithLp.toLp 2
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]

def spatialPartial (g : Vec → ℝ) (x : Vec) (i : Fin 3) : ℝ :=
  fderiv ℝ g x (basis i)
def divergence (F : Vec → Vec) (x : Vec) : ℝ :=
  ∑ i : Fin 3, spatialPartial (fun y => F y i) x i

def curl (F : Vec → Vec) (x : Vec) : Vec := WithLp.toLp 2
  ![spatialPartial (fun y => F y 2) x 1 - spatialPartial (fun y => F y 1) x 2,
    spatialPartial (fun y => F y 0) x 2 - spatialPartial (fun y => F y 2) x 0,
    spatialPartial (fun y => F y 1) x 0 - spatialPartial (fun y => F y 0) x 1]

structure Species (ι : Type) [Fintype ι] where
  kappa : ι → ℝ
  weight : ι → ℝ
  kappa_ne : ∀ a, kappa a ≠ 0
  weight_ne : ∀ a, weight a ≠ 0
  ratio_pos : ∀ a, 0 < weight a / kappa a

variable {ι : Type} [Fintype ι]

def rho (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : ℝ :=
  ∑ a, σ.weight a * ∫ v : Vec, g a (x, v)
def current (σ : Species ι) (g : ι → Phase → ℝ) (x : Vec) : Vec :=
  ∑ a, σ.weight a • ∫ v : Vec, g a (x, v) • velocity v

structure Datum (ι : Type) where
  f₀ : ι → Phase → ℝ
  E₀ : Vec → Vec
  B₀ : Vec → Vec



structure Solution (ι : Type) where
  f : ι → Particle
  E : Field
  B : Field

def particleHalfSpace : Set (ℝ × Phase) := {z | 0 ≤ z.1}
def fieldHalfSpace : Set (ℝ × Vec) := {z | 0 ≤ z.1}



def CompactOnFiniteHorizons (s : Solution ι) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ K : Set Phase, IsCompact K ∧
    ∀ a, ∀ t ∈ Icc 0 T, tsupport (fun z => s.f a (t, z)) ⊆ K




end RVMS
end

end OAI

end

section

namespace OAI

noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal
open scoped Topology ContDiff ENNReal
open Set
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace RVM

section PositiveExtension
variable {H W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def positiveTimeCut (a t : ℝ) : ℝ := Real.smoothTransition ((t-a/4)/(a/4))


lemma contDiff_positiveTimeCut (a : ℝ) : ContDiff ℝ ∞ (positiveTimeCut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (a/4))
lemma positiveTimeCut_zero {a t : ℝ} (ha : 0<a) (ht : t≤a/4) : positiveTimeCut a t=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
lemma positiveTimeCut_one {a t : ℝ} (ha : 0<a) (ht : a/2≤t) : positiveTimeCut a t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by positivity : 0<a/4)).mpr
  linarith






end PositiveExtension








end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

namespace RVM

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology ContDiff RealInnerProductSpace
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open scoped Topology ContDiff NNReal
open Set MeasureTheory
open Set MeasureTheory Filter
open scoped Topology ContDiff
open Set MeasureTheory Metric Filter ODE
open scoped Topology NNReal ContDiff

section WithinFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]






omit [NormedSpace ℝ E] in



variable [FiniteDimensional ℝ E]







end WithinFlow


lemma cross_smul_right (a b : Vec) (c : ℝ) : cross a (c • b) = c • cross a b := by
  ext i
  fin_cases i <;> simp [cross] <;> ring





open Set MeasureTheory Filter Metric ODE

section SlabUniqueness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end SlabUniqueness





open Set MeasureTheory Filter Metric

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]




omit [FiniteDimensional ℝ E] in




end












section HaarFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


end HaarFlow






open Set Filter Metric MeasureTheory















end RVM

end

end OAI

end

section

namespace OAI

noncomputable section

open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
open Set
open Set MeasureTheory
open scoped ENNReal
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace

namespace RVM

def upperTimeCut (τ H t : ℝ) : ℝ := positiveTimeCut (2*(H-τ)) (H-t)

lemma contDiff_upperTimeCut (τ H : ℝ) : ContDiff ℝ ∞ (upperTimeCut τ H) :=
  (contDiff_positiveTimeCut _).comp (contDiff_const.sub contDiff_id)


lemma upperTimeCut_one {τ H t : ℝ} (hτ : τ < H) (ht : t ≤ τ) :
    upperTimeCut τ H t = 1 := by
  apply positiveTimeCut_one (by linarith)
  linarith

lemma upperTimeCut_zero {τ H t : ℝ} (hτ : τ < H) (ht : (τ+H)/2 ≤ t) :
    upperTimeCut τ H t = 0 := by
  apply positiveTimeCut_zero (by linarith)
  linarith

section Generic
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def upperTimeExtend (τ H : ℝ) (F : ℝ × X → W) (p : ℝ × X) : W :=
  upperTimeCut τ H p.1 • F p

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma upperTimeExtend_eq {τ H t : ℝ} (hτ : τ < H) (ht : t ≤ τ)
    (F : ℝ × X → W) (x : X) : upperTimeExtend τ H F (t,x)=F (t,x) := by
  simp only [upperTimeExtend,upperTimeCut_one hτ ht,one_smul]


omit [NormedSpace ℝ X] in
lemma upperTimeExtend_eventually_zero {τ H : ℝ} (hτ : τ < H)
    (F : ℝ × X → W) {p : ℝ × X} (hp : (τ+H)/2 < p.1) :
    upperTimeExtend τ H F =ᶠ[𝓝 p] (fun _ => 0) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  simp only [upperTimeExtend,upperTimeCut_zero hτ hq.le,zero_smul]


omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma derivWithin_upperTimeExtend {τ H t : ℝ} (hτ : τ < H) (ht : t < τ)
    (F : ℝ × X → W) (x : X) (S : Set ℝ) :
    derivWithin (fun r => upperTimeExtend τ H F (r,x)) S t =
      derivWithin (fun r => F (r,x)) S t := by
  have he : (fun r => upperTimeExtend τ H F (r,x)) =ᶠ[𝓝 t] (fun r => F (r,x)) := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact upperTimeExtend_eq hτ hr.le F x
  exact he.filter_mono nhdsWithin_le_nhds |>.derivWithin_eq (upperTimeExtend_eq hτ ht.le F x)
end Generic

lemma timeContinuousL2_upperTimeExtend {τ H : ℝ} (hτ : τ < H) (hH : 0 ≤ H)
    {F : Field} (hF : ∃ F₂ : ℝ → Lp Vec 2 (volume : Measure Vec),
      ContinuousOn F₂ (Icc 0 H) ∧ ∀ t ∈ Icc 0 H,
        (F₂ t : Vec → Vec) =ᵐ[volume] (fun x => F (t,x))) :
    TimeContinuousL2 (upperTimeExtend τ H F) := by
  obtain ⟨F₂,hc,he⟩ := hF
  refine ⟨fun t => upperTimeCut τ H t • F₂ (min t H),?_,?_⟩
  · exact (contDiff_upperTimeCut τ H).continuous.continuousOn.smul
      (hc.comp (continuous_id.min continuous_const).continuousOn
        (fun t ht => ⟨le_min ht hH,min_le_right _ _⟩))
  · intro t ht
    have hl := Lp.coeFn_smul (upperTimeCut τ H t) (F₂ (min t H))
    by_cases htH : t ≤ H
    · rw [min_eq_left htH] at hl
      filter_upwards [hl,he t ⟨ht,htH⟩] with x hx hx'
      simpa only [min_eq_left htH,upperTimeExtend,Pi.smul_apply,hx'] using hx
    · have hz := upperTimeCut_zero hτ (show (τ+H)/2 ≤ t by linarith)
      filter_upwards [hl] with x hx
      simpa only [hz,upperTimeExtend,zero_smul,Pi.zero_apply,Pi.smul_apply] using hx







end RVM

end

end OAI

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5

namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι]

/-- A density and the common fields. This slice need not solve single-species Maxwell. -/
def sourceSlice (s : Solution ι) (b : ι) : RVM.Solution := ⟨s.f b,s.E,s.B⟩

omit [Fintype ι] in
lemma sourceSlice_compact {s : Solution ι} (hc : CompactOnFiniteHorizons s) (b : ι) :
    RVM.CompactOnFiniteHorizons (sourceSlice s b) := by
  intro T ht
  obtain ⟨K,hK,h⟩ := hc T ht
  exact ⟨K,hK,h b⟩



end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}
/-- Kernel adapter only: these scaled fields need not solve Maxwell for this density. -/
def kernelSlice (σ : Species ι) (s : Solution ι) (b : ι) : RVM.Solution :=
  ⟨s.f b, fun p => σ.kappa b • s.E p, fun p => σ.kappa b • s.B p⟩
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS.MomentDivision
open OAI.RVM
noncomputable section
open MeasureTheory Set
open Filter Set
open scoped Topology
open scoped Topology Pointwise
open Set MeasureTheory Metric ODE
open scoped Topology NNReal
open scoped ContDiff
open Set MeasureTheory Metric
open Set MeasureTheory Metric Filter ODE
open Set MeasureTheory Filter Metric ODE
open Set MeasureTheory Filter Metric
open scoped Topology NNReal ContDiff
open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace NNReal
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal RealInnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
open Set
open Set MeasureTheory
open scoped ENNReal
open scoped Topology ContDiff ENNReal
open scoped Topology ContDiff
open scoped Topology ContDiff NNReal
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace





def VB (s : RVM.Solution) (H : ℝ) : Prop :=
  ContDiffOn ℝ 1 s.f RVM.particleHalfSpace ∧ ContDiffOn ℝ 1 s.E RVM.fieldHalfSpace ∧
  ContDiffOn ℝ 1 s.B RVM.fieldHalfSpace ∧ True ∧ True ∧ True ∧ RVM.CompactOnFiniteHorizons s ∧
  (∀ {r : ℝ}, 0 < r → r < H → ∀ x v : RVM.Vec,
    fderiv ℝ s.f (r,x,v) (1, RVM.velocity v, s.E (r,x) + RVM.cross (RVM.velocity v) (s.B (r,x))) = 0) ∧ True


lemma VB.regularParticle {s : RVM.Solution} {H : ℝ}
    (hs : VB s H) : RegularParticle s.f := ⟨hs.1,hs.2.2.2.2.2.2.1⟩





end
end OAI.RVMS.MomentDivision

namespace OAI.RVMS
noncomputable section
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι}
end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open MeasureTheory Set
open scoped ContDiff
variable {ι : Type} [Fintype ι]
def EquationsBefore (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop := ∀ t, 0 ≤ t → t < H →
  (∀ a x v,
    derivWithin (fun t' => s.f a (t', x, v)) (Ici 0) t +
    (∑ i : Fin 3, velocity v i * spatialPartial (fun y => s.f a (t, y, v)) x i) +
    (∑ i : Fin 3, (σ.kappa a • (s.E (t, x) + cross (velocity v) (s.B (t, x)))) i *
      spatialPartial (fun v' => s.f a (t, x, v')) v i) = 0) ∧
  (∀ x, derivWithin (fun t' => s.E (t', x)) (Ici 0) t -
    curl (fun y => s.B (t, y)) x = -current σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, derivWithin (fun t' => s.B (t', x)) (Ici 0) t +
    curl (fun y => s.E (t, y)) x = 0) ∧
  (∀ x, divergence (fun y => s.E (t, y)) x = rho σ (fun a z => s.f a (t, z)) x) ∧
  (∀ x, divergence (fun y => s.B (t, y)) x = 0)






end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι} {H : ℝ}

/-- Classical regularity on the half-space, with the equations required only before `H`. -/
structure ClassicalUpTo (σ : Species ι) (s : Solution ι) (H : ℝ) : Prop where
  f1 : ∀ b, ContDiffOn ℝ 1 (s.f b) particleHalfSpace
  E1 : ContDiffOn ℝ 1 s.E fieldHalfSpace
  B1 : ContDiffOn ℝ 1 s.B fieldHalfSpace
  compact : CompactOnFiniteHorizons s
  eq : EquationsBefore σ s H

lemma kernelSlice_VB_before (hs : ClassicalUpTo σ s H) (b : ι) :
    MomentDivision.VB (kernelSlice σ s b) H := by
  refine ⟨hs.f1 b, (contDiffOn_const (c:=σ.kappa b)).smul hs.E1,
    (contDiffOn_const (c:=σ.kappa b)).smul hs.B1, trivial, trivial,
    trivial, sourceSlice_compact hs.compact b, ?_, trivial⟩
  intro r hr hrH z v
  simp only [kernelSlice, RVM.cross_smul_right, ← smul_add]
  have hd : DifferentiableAt ℝ (s.f b) (r,z,v) :=
    RVM.particle_differentiableAt_positive (s:=sourceSlice s b) (hs.f1 b) hr z v
  rw [RVM.full_directional_derivative hd]
  have h := (hs.eq r hr.le hrH).1 b z v
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hr)] at h
















/-- Multispecies upper time cutoff of a prefix (generalizes OpenAI `cutoffPrefix`). -/
def msCutoff (τ H : ℝ) (s : Solution ι) : Solution ι :=
  ⟨fun b => RVM.upperTimeExtend τ H (s.f b), RVM.upperTimeExtend τ H s.E, RVM.upperTimeExtend τ H s.B⟩

omit [Fintype ι] in
lemma msCutoff_eq {τ t : ℝ} (hτH : τ < H) (ht : t ≤ τ) (s : Solution ι) :
    (∀ b z, (msCutoff τ H s).f b (t,z)=s.f b (t,z)) ∧
    (∀ x, (msCutoff τ H s).E (t,x)=s.E (t,x)) ∧
    (∀ x, (msCutoff τ H s).B (t,x)=s.B (t,x)) :=
  ⟨fun b => RVM.upperTimeExtend_eq hτH ht (s.f b), RVM.upperTimeExtend_eq hτH ht s.E,
    RVM.upperTimeExtend_eq hτH ht s.B⟩


lemma msCutoff_equations {τ : ℝ} (hτH : τ < H) (hs : EquationsBefore σ s H) :
    EquationsBefore σ (msCutoff τ H s) τ := by
  intro t ht htτ
  have hh := hs t ht (htτ.trans hτH)
  have hf (b : ι) (x v : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ (s.f b) (x,v) (Ici 0)
  have hE (x : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ s.E x (Ici 0)
  have hB (x : Vec) := RVM.derivWithin_upperTimeExtend hτH htτ s.B x (Ici 0)
  simp only [msCutoff]
  simp only [hf,hE,hB]
  simpa only [RVM.upperTimeExtend,RVM.upperTimeCut_one hτH htτ.le,one_smul] using hh




end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
lemma particle_difference_direction_before_msVB {H : ℝ} {s₁ s₂ : Solution}
    (hs₁ : RVMS.MomentDivision.VB s₁ H) (hs₂ : RVMS.MomentDivision.VB s₂ H) {t : ℝ} (ht : 0 < t) (hth : t < H) (x v : Vec) :
    fderiv ℝ (particleBySpacetime (squareDifference s₁ s₂)) ((t,x),v)
      ((1,velocity v),s₁.E (t,x)+cross (velocity v) (s₁.B (t,x))) =
      -(s₁.f (t,x,v)-s₂.f (t,x,v)) *
        fderiv ℝ (fun w => s₂.f (t,x,w)) v
          ((s₁.E (t,x)-s₂.E (t,x))+cross (velocity v) (s₁.B (t,x)-s₂.B (t,x))) := by
  have hd₁ := particle_differentiableAt_positive hs₁.1 ht x v
  have hd₂ := particle_differentiableAt_positive hs₂.1 ht x v
  have hsp₁ : DifferentiableAt ℝ (particleBySpacetime s₁.f) ((t,x),v) :=
    (hd₁.comp ((t,x),v) ((contDiff_reassociate (k := 1)).differentiable (by simp) _))
  have hsp₂ : DifferentiableAt ℝ (particleBySpacetime s₂.f) ((t,x),v) :=
    (hd₂.comp ((t,x),v) ((contDiff_reassociate (k := 1)).differentiable (by simp) _))
  have he₁ := hs₁.2.2.2.2.2.2.2.1 ht hth x v
  rw [← fderiv_particleBySpacetime hd₁] at he₁
  have he₂ := hs₂.2.2.2.2.2.2.2.1 ht hth x v
  rw [← fderiv_particleBySpacetime hd₂] at he₂
  change fderiv ℝ (fun z => ((particleBySpacetime s₁.f-particleBySpacetime s₂.f) z)^2/2)
     ((t,x),v) _ = _
  rw [fderiv_square_half (hsp₁.sub hsp₂), fderiv_sub hsp₁ hsp₂]
  simp only [sub_apply,Pi.sub_apply,he₁,zero_sub]
  have hcross : cross (velocity v) (s₁.B (t,x)-s₂.B (t,x)) =
      cross (velocity v) (s₁.B (t,x))-cross (velocity v) (s₂.B (t,x)) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [hcross]
  have hh : (((1:ℝ),velocity v),s₁.E (t,x)+cross (velocity v) (s₁.B (t,x))) =
      ((1,velocity v),s₂.E (t,x)+cross (velocity v) (s₂.B (t,x))) +
        ((0,0),(s₁.E (t,x)-s₂.E (t,x))+(cross (velocity v) (s₁.B (t,x))-cross (velocity v) (s₂.B (t,x)))) := by
    apply Prod.ext
    · simp
    · dsimp
      abel
  rw [hh,map_add,he₂,zero_add]
  have hv := fderiv_velocity_slice hsp₂
  change ∀ b, fderiv ℝ (fun v => s₂.f (t,x,v)) v b =
    fderiv ℝ (particleBySpacetime s₂.f) ((t,x),v) ((0,0),b) at hv
  rw [← hv]
  simp only [particleBySpacetime]
  ring

lemma squareDifference_regular_before_msVB {H : ℝ} {s₁ s₂ : Solution}
    (h₁ : RVMS.MomentDivision.VB s₁ H) (h₂ : RVMS.MomentDivision.VB s₂ H) :
    RegularParticle (squareDifference s₁ s₂) := by
  refine ⟨((h₁.1.sub h₂.1).pow 2).div_const 2,?_⟩
  intro T hT
  obtain ⟨K₁,hK₁,hz₁⟩ := h₁.regularParticle.2 T hT
  obtain ⟨K₂,hK₂,hz₂⟩ := h₂.regularParticle.2 T hT
  refine ⟨K₁ ∪ K₂,hK₁.union hK₂,?_⟩
  intro t ht
  apply closure_minimal ?_ (hK₁.union hK₂).isClosed
  intro z hz
  by_contra hn
  have hf₁ : s₁.f (t,z)=0 := image_eq_zero_of_notMem_tsupport (f := fun z => s₁.f (t,z))
    (fun hh => hn (Or.inl (hz₁ t ht hh)))
  have hf₂ : s₂.f (t,z)=0 := image_eq_zero_of_notMem_tsupport (f := fun z => s₂.f (t,z))
    (fun hh => hn (Or.inr (hz₂ t ht hh)))
  exact hz (by simp [squareDifference,hf₁,hf₂])

lemma particle_difference_local_before_msVB {H : ℝ} {s₁ s₂ : Solution}
    (h₁ : RVMS.MomentDivision.VB s₁ H) (h₂ : RVMS.MomentDivision.VB s₂ H) {t : ℝ} (ht : 0 < t) (hth : t < H) (x : Vec) :
    deriv (fun r => particleMoment (squareDifference s₁ s₂) (fun _ => (1:ℝ)) (r,x)) t +
      divergence (fun y => particleMoment (squareDifference s₁ s₂) velocity (t,y)) x =
      ∫ v : Vec, -(s₁.f (t,x,v)-s₂.f (t,x,v)) *
        fderiv ℝ (fun w => s₂.f (t,x,w)) v
          ((s₁.E (t,x)-s₂.E (t,x))+cross (velocity v) (s₁.B (t,x)-s₂.B (t,x))) := by
  have hf := squareDifference_regular_before_msVB h₁ h₂
  obtain ⟨U,K,hU,hK,hp,hF,hz⟩ := hf.local_data ht x
  have he := particle_number_balance_param (s₁.E (t,x)) (s₁.B (t,x)) hU hK hp hF hz
  have he' : (∫ v : Vec, fderiv ℝ (particleBySpacetime (squareDifference s₁ s₂)) ((t,x),v)
      ((1,velocity v),s₁.E (t,x)+cross (velocity v) (s₁.B (t,x)))) = _ :=
    integral_congr_ae (Filter.Eventually.of_forall (particle_difference_direction_before_msVB h₁ h₂ ht hth x))
  rw [he'] at he
  have hn := (hf.moment_regular (w := fun _ => (1:ℝ)) contDiff_const).contDiffAt (x := (t,x))
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)
  rw [deriv_time_slice (hn.differentiableAt (by simp))]
  apply Eq.trans ?_ he
  congr 1
  · congr 2
    ext p
    exact particleMoment_one _ p
  · apply Finset.sum_congr rfl
    intro i _
    have hflux := (hf.moment_regular contDiff_velocity).contDiffAt (x := (t,x))
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)
    have hc : DifferentiableAt ℝ (fun p => particleMoment (squareDifference s₁ s₂) velocity p i) (t,x) :=
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).differentiableAt.comp (t,x)
        (hflux.differentiableAt (by simp))
    rw [spatialPartial_time_slice hc]
    have heq : (fun p : ℝ × Vec => particleMoment (squareDifference s₁ s₂) velocity p i) =ᶠ[nhds (t,x)]
        (fun p => ∫ v : Vec, velocity v i * particleBySpacetime (squareDifference s₁ s₂) (p,v)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with p hp
      exact hf.moment_component (contDiff_velocity (k := 1)).continuous hp.le p.2 i
    rw [heq.fderiv_eq (𝕜 := ℝ)]

end
end OAI.RVM
namespace OAI.RVMS
noncomputable section
lemma ms_difference_maxwell_local_before {ι : Type} [Fintype ι] {σ : Species ι} {H : ℝ} {s₁ s₂ : Solution ι}
    (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) {t : ℝ} (ht : 0 < t) (hth : t < H) (x : Vec) :
    deriv (fun r => (‖s₁.E (r,x)-s₂.E (r,x)‖^2+‖s₁.B (r,x)-s₂.B (r,x)‖^2)/2) t +
      divergence (fun y => cross (s₁.E (t,y)-s₂.E (t,y)) (s₁.B (t,y)-s₂.B (t,y))) x =
        -dot (s₁.E (t,x)-s₂.E (t,x))
          (current σ (fun b z => s₁.f b (t,z)) x-current σ (fun b z => s₂.f b (t,z)) x) := by
  have hE₁ := RVM.field_differentiableAt_positive h₁.E1 ht x
  have hB₁ := RVM.field_differentiableAt_positive h₁.B1 ht x
  have hE₂ := RVM.field_differentiableAt_positive h₂.E1 ht x
  have hB₂ := RVM.field_differentiableAt_positive h₂.B1 ht x
  have hE₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.E (r,x)) t := hE₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₁t : DifferentiableAt ℝ (fun r : ℝ => s₁.B (r,x)) t := hB₁.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.E (r,x)) t := hE₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hB₂t : DifferentiableAt ℝ (fun r : ℝ => s₂.B (r,x)) t := hB₂.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hE₁x : DifferentiableAt ℝ (fun y : Vec => s₁.E (t,y)) x := hE₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₁x : DifferentiableAt ℝ (fun y : Vec => s₁.B (t,y)) x := hB₁.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hE₂x : DifferentiableAt ℝ (fun y : Vec => s₂.E (t,y)) x := hE₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hB₂x : DifferentiableAt ℝ (fun y : Vec => s₂.B (t,y)) x := hB₂.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have he₁ := (h₁.eq t ht.le hth).2.1 x
  have hb₁ := (h₁.eq t ht.le hth).2.2.1 x
  have he₂ := (h₂.eq t ht.le hth).2.1 x
  have hb₂ := (h₂.eq t ht.le hth).2.2.1 x
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at he₁ hb₁ he₂ hb₂
  apply RVM.maxwell_energy_balance (E := s₁.E-s₂.E) (B := s₁.B-s₂.B) (hE₁.sub hE₂) (hB₁.sub hB₂)
  · change deriv ((fun r => s₁.E (r,x))-(fun r => s₂.E (r,x))) t -
      RVM.curl ((fun y => s₁.B (t,y))-(fun y => s₂.B (t,y))) x = _
    rw [deriv_sub hE₁t hE₂t,RVM.curl_sub hB₁x hB₂x]
    calc
      _ = (deriv (fun r => s₁.E (r,x)) t-curl (fun y => s₁.B (t,y)) x)-
        (deriv (fun r => s₂.E (r,x)) t-curl (fun y => s₂.B (t,y)) x) := by abel
      _ = _ := by rw [he₁,he₂]; abel
  · change deriv ((fun r => s₁.B (r,x))-(fun r => s₂.B (r,x))) t +
      RVM.curl ((fun y => s₁.E (t,y))-(fun y => s₂.E (t,y))) x = _
    rw [deriv_sub hB₁t hB₂t,RVM.curl_sub hE₁x hE₂x]
    calc
      _ = (deriv (fun r => s₁.B (r,x)) t+curl (fun y => s₁.E (t,y)) x)-
        (deriv (fun r => s₂.B (r,x)) t+curl (fun y => s₂.E (t,y)) x) := by abel
      _ = _ := by rw [hb₁,hb₂]; simp

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
lemma signed_difference_source_pointwise (k w : ℝ) {g L : ℝ} {D : Vec →L[ℝ] ℝ} {E B : Vec}
    (hL : 0 ≤ L) (hD : ‖D‖ ≤ L) (v : Vec) :
    -k*(g*D (E+cross (velocity v) B))-w*dot E (g • velocity v) ≤
      (2*(|k| *L+|w|))*(g^2/2+(‖E‖^2+‖B‖^2)/2) := by
  have hu := (norm_velocity_lt_one v).le
  have hK : ‖E+cross (velocity v) B‖ ≤ ‖E‖+‖B‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_cross_le _ _).trans (mul_le_of_le_one_left (norm_nonneg B) hu)))
  have hd : |D (E+cross (velocity v) B)| ≤ L*(‖E‖+‖B‖) :=
    (D.le_opNorm _).trans (mul_le_mul hD hK (norm_nonneg _) hL)
  have hdot : |dot E (g • velocity v)| ≤ ‖E‖*|g| := by
    rw [dot_eq_inner]
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg g) hu) (norm_nonneg E)
  have hab : |g| *(‖E‖+‖B‖) ≤ g^2+(‖E‖^2+‖B‖^2)/2 := by
    nlinarith [sq_nonneg (|g|-‖E‖),sq_nonneg (|g|-‖B‖),sq_abs g]
  calc
    _ ≤ |k| *(|g| *|D (E+cross (velocity v) B)|)+|w| *|dot E (g • velocity v)| := by
      have h := neg_le_abs (k*(g*D (E+cross (velocity v) B)))
      have h' := neg_le_abs (w*dot E (g • velocity v))
      simp only [abs_mul] at h h'; linarith
    _ ≤ |k| *(|g| *(L*(‖E‖+‖B‖)))+|w| *(‖E‖*|g|) := by gcongr
    _ ≤ (|k| *L+|w|)*(|g| *(‖E‖+‖B‖)) := by
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg w) (abs_nonneg g)) (norm_nonneg B)]
    _ ≤ (|k| *L+|w|)*(g^2+(‖E‖^2+‖B‖^2)/2) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ |k| *L+|w| by positivity) (add_nonneg (sq_nonneg ‖E‖) (sq_nonneg ‖B‖))]

lemma compact_signed_difference_source_bound
    (k w : ℝ) {g : Vec → ℝ} {D : Vec → (Vec →L[ℝ] ℝ)} {K : Set Vec} {L : ℝ} (E B : Vec)
    (hg : Continuous g) (hD : Continuous D) (hK : IsCompact K)
    (hz : ∀ v ∉ K, g v=0) (hL : 0 ≤ L) (hDb : ∀ v, ‖D v‖ ≤ L) :
    (∫ v : Vec, -k*(g v * D v (E+cross (velocity v) B))-w*dot E (g v • velocity v)) ≤
      ((2*(|k| *L+|w|))*(1+(volume K).toReal))*
        ((‖E‖^2+‖B‖^2)/2+(∫ v : Vec, (g v)^2/2)) := by
  let c : ℝ := (‖E‖^2+‖B‖^2)/2
  have hc : 0 ≤ c := div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  have hgI : Integrable (fun v : Vec => (g v)^2/2) :=
    ((hg.pow 2).div_const 2).integrable_of_hasCompactSupport (by
      apply compactSupport_of_zero_off hK
      intro v hv
      simp [hz v hv])
  have hsC : Continuous (fun v : Vec => -k*(g v * D v (E+cross (velocity v) B))-w*dot E (g v • velocity v)) := by
    apply Continuous.sub (continuous_const.mul (hg.mul (hD.clm_apply (contDiff_lorentz (k := 1) E B).continuous)))
    simp_rw [dot_eq_inner]
    exact continuous_const.mul (continuous_const.inner (hg.smul (contDiff_velocity (k := 1)).continuous))
  have hs0 : ∀ v ∉ K, -k*(g v * D v (E+cross (velocity v) B))-w*dot E (g v • velocity v) = 0 := by
    intro v hv
    simp [hz v hv,dot]
  have hsI : Integrable (fun v : Vec => -k*(g v * D v (E+cross (velocity v) B))-w*dot E (g v • velocity v)) := hsC.integrable_of_hasCompactSupport (compactSupport_of_zero_off hK hs0)
  have hcI : IntegrableOn (fun _ : Vec => c) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have hm : (∫ v : Vec, (g v)^2/2) ≥ 0 := integral_nonneg (fun v => by positivity)
  calc
    _ = ∫ v in K, -k*(g v * D v (E+cross (velocity v) B))-w*dot E (g v • velocity v) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hs0).symm
    _ ≤ ∫ v in K, (2*(|k| *L+|w|))*((g v)^2/2+c) := by
      apply integral_mono hsI.integrableOn ((hgI.integrableOn.add hcI).const_mul _)
      intro v
      exact signed_difference_source_pointwise k w hL (hDb v) v
    _ = (2*(|k| *L+|w|))*((∫ v : Vec, (g v)^2/2)+(volume K).toReal*c) := by
      rw [integral_const_mul,integral_add hgI.integrableOn hcI,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by simp [hz v hv]),
        integral_const]
      simp [measureReal_def]
    _ ≤ _ := by
      have hv := ENNReal.toReal_nonneg (a := volume K)
      dsimp [c] at *
      nlinarith [mul_nonneg hv hm,mul_nonneg (by positivity : 0 ≤ 2*(|k| *L+|w|))
        (add_nonneg (mul_nonneg hv hm) hc)]


end
end OAI.RVM

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {ι : Type} [Fintype ι] {σ : Species ι} {H : ℝ} {s₁ s₂ : Solution ι}
abbrev msSq (s₁ s₂ : Solution ι) (b : ι) : Particle := fun p => (s₁.f b p-s₂.f b p)^2/2
abbrev msPN (s₁ s₂ : Solution ι) (b : ι) := RVM.particleMoment (msSq s₁ s₂ b) (fun _ => (1:ℝ))
abbrev msPF (s₁ s₂ : Solution ι) (b : ι) := RVM.particleMoment (msSq s₁ s₂ b) velocity
abbrev msDJ (s₁ s₂ : Solution ι) (b : ι) (t : ℝ) (x : Vec) := RVM.current (fun z => s₁.f b (t,z)) x - RVM.current (fun z => s₂.f b (t,z)) x
lemma msSq_regular (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) (b : ι) :
    RVM.RegularParticle (msSq s₁ s₂ b) := RVM.squareDifference_regular_before_msVB (kernelSlice_VB_before h₁ b) (kernelSlice_VB_before h₂ b)
lemma species_difference_estimate (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) (b : ι)
    {T : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x : Vec,
    deriv (fun r => msPN s₁ s₂ b (r,x)) t + divergence (fun y => msPF s₁ s₂ b (t,y)) x -
      σ.weight b * dot (s₁.E (t,x)-s₂.E (t,x)) (msDJ s₁ s₂ b t x) ≤
      C * ((‖s₁.E (t,x)-s₂.E (t,x)‖^2+‖s₁.B (t,x)-s₂.B (t,x)‖^2)/2+msPN s₁ s₂ b (t,x)) := by
  have r₁ := (kernelSlice_VB_before h₁ b).regularParticle
  have r₂ := (kernelSlice_VB_before h₂ b).regularParticle
  obtain ⟨K₁,hK₁,hs₁⟩ := r₁.2 T hT
  obtain ⟨K₂,hK₂,hs₂⟩ := r₂.2 T hT
  let K : Set Vec := Prod.snd '' (K₁ ∪ K₂)
  have hK : IsCompact K := (hK₁.union hK₂).image continuous_snd
  obtain ⟨L,hL,hLb⟩ := r₂.velocity_derivative_bound hT
  refine ⟨(2*(|σ.kappa b| * L + |σ.weight b|))*(1+(volume K).toReal),by positivity,?_⟩
  intro t ht x

  have hf₁ := r₁.slice ht.1.le x
  have hf₂ := r₂.slice ht.1.le x
  have hz : ∀ v ∉ K, s₁.f b (t,x,v)-s₂.f b (t,x,v)=0 := by
    intro v hv
    have hnot₁ : (x,v) ∉ tsupport (fun z => s₁.f b (t,z)) := by
      intro hh
      exact hv ⟨(x,v),Or.inl (hs₁ t ⟨ht.1.le,ht.2.le⟩ hh),rfl⟩
    have hnot₂ : (x,v) ∉ tsupport (fun z => s₂.f b (t,z)) := by
      intro hh
      exact hv ⟨(x,v),Or.inr (hs₂ t ⟨ht.1.le,ht.2.le⟩ hh),rfl⟩
    rw [image_eq_zero_of_notMem_tsupport hnot₁,image_eq_zero_of_notMem_tsupport hnot₂,sub_self]
  let E := s₁.E (t,x)-s₂.E (t,x)
  let B := s₁.B (t,x)-s₂.B (t,x)
  let g := fun v : Vec => s₁.f b (t,x,v)-s₂.f b (t,x,v)
  let D := fderiv ℝ (fun w => s₂.f b (t,x,w))
  have hgc : Continuous g := hf₁.1.continuous.sub hf₂.1.continuous
  have hdc : Continuous D := hf₂.1.continuous_fderiv (by simp)
  have hgK : HasCompactSupport g := hf₁.2.sub hf₂.2
  have hi : Integrable (fun v => -σ.kappa b*(g v * D v (E+RVM.cross (RVM.velocity v) B))) :=
    (continuous_const.mul (hgc.mul (hdc.clm_apply (RVM.contDiff_lorentz (k:=1) E B).continuous))).integrable_of_hasCompactSupport
      (hgK.mul_right.mul_left)
  have hjI : Integrable (fun v => g v • RVM.velocity v) := (hgc.smul (RVM.contDiff_velocity (k:=1)).continuous).integrable_of_hasCompactSupport hgK.smul_right
  have hj : (∫ v : Vec, g v • RVM.velocity v) = msDJ s₁ s₂ b t x := by
    simp only [g,sub_smul,msDJ,RVM.current]
    exact integral_sub (r₁.moment_integrable (RVM.contDiff_velocity (k:=1)).continuous ht.1.le x)
      (r₂.moment_integrable (RVM.contDiff_velocity (k:=1)).continuous ht.1.le x)
  have hb := RVM.compact_signed_difference_source_bound (σ.kappa b) (σ.weight b) E B hgc hdc hK hz hL (hLb t ht x)
  simp only [RVM.dot_eq_inner] at hb
  rw [integral_sub hi ((hjI.const_inner E).const_mul _),integral_const_mul (σ.weight b),integral_inner hjI,hj] at hb
  have hp := RVM.particle_difference_local_before_msVB (kernelSlice_VB_before h₁ b) (kernelSlice_VB_before h₂ b) ht.1 (ht.2.trans_le hTH) x
  change deriv (fun r => msPN s₁ s₂ b (r,x)) t + divergence (fun y => msPF s₁ s₂ b (t,y)) x = _ at hp
  rw [hp]
  change _ - σ.weight b * RVM.dot E (msDJ s₁ s₂ b t x) ≤ _
  rw [RVM.dot_eq_inner, msPN, RVM.particleMoment_one]
  convert hb using 2
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [kernelSlice,←smul_sub,RVM.cross_smul_right,←smul_add,map_smul,smul_eq_mul]
  dsimp [D,E,B,g]; ring

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {σ : Species ι} {s : Solution ι} {d : Datum ι}




lemma divergence_finsum {F : ι → Vec → Vec} (c : ι → ℝ) {x : Vec}
    (hF : ∀ b, DifferentiableAt ℝ (F b) x) :
    RVM.divergence (fun y => ∑ b, c b • F b y) x = ∑ b, c b * RVM.divergence (F b) x := by
  have h : HasFDerivAt (fun y => ∑ b, c b • F b y) (∑ b, c b • fderiv ℝ (F b) x) x :=
    HasFDerivAt.fun_sum (fun b _ => ((hF b).hasFDerivAt.const_smul (c b)))
  unfold RVM.divergence RVM.spatialPartial
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hci : ∀ b, HasFDerivAt (fun y => F b y i) ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).comp
      (fderiv ℝ (F b) x)) x := fun b =>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x (hF b).hasFDerivAt
  have hc' : HasFDerivAt (fun y => (∑ b, c b • F b y) i)
      (∑ b, c b • (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ (F b) x)) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => ((hci b).const_smul (c b)))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp
  rw [show (fun y => ((fun y => ∑ b, c b • F b y) y).ofLp i) = fun y => (∑ b, c b • F b y) i from rfl,
    hc'.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [show (fun y => (F b y).ofLp i) = fun y => F b y i from rfl, (hci b).fderiv]







end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {ι : Type} [Fintype ι] {σ : Species ι} {H : ℝ} {s₁ s₂ : Solution ι}
abbrev msFE (a b : Solution ι) (p : ℝ × Vec) := (‖a.E p-b.E p‖^2+‖a.B p-b.B p‖^2)/2
abbrev msFF (a b : Solution ι) (p : ℝ × Vec) := RVM.cross (a.E p-b.E p) (a.B p-b.B p)
abbrev msDE (a b : Solution ι) (p : ℝ × Vec) := msFE a b p + ∑ i, msPN a b i p
abbrev msDF (a b : Solution ι) (p : ℝ × Vec) := msFF a b p + ∑ i, msPF a b i p
lemma msPN_nonneg (b : ι) (p : ℝ × Vec) : 0 ≤ msPN s₁ s₂ b p := by
  rw [msPN,RVM.particleMoment_one]; exact integral_nonneg (fun v => by dsimp [msSq]; positivity)
lemma msFE_regular (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) :
    ContDiffOn ℝ 1 (msFE s₁ s₂) fieldHalfSpace :=
  (((h₁.E1.sub h₂.E1).norm_sq ℝ).add ((h₁.B1.sub h₂.B1).norm_sq ℝ)).div_const 2
lemma msFF_regular (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) :
    ContDiffOn ℝ 1 (msFF s₁ s₂) fieldHalfSpace := RVM.contDiff_cross.contDiffOn.comp ((h₁.E1.sub h₂.E1).prodMk (h₁.B1.sub h₂.B1)) (fun _ _ => mem_univ _)
lemma msDE_regular (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) :
    ContDiffOn ℝ 1 (msDE s₁ s₂) (Ioi 0 ×ˢ (univ : Set Vec)) :=
  ((msFE_regular h₁ h₂).mono (show Ioi 0 ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace from fun p hp => show 0 ≤ p.1 from hp.1.le)).add (ContDiffOn.sum (fun b _ => (msSq_regular h₁ h₂ b).moment_regular contDiff_const))
lemma msDF_regular (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H) :
    ContDiffOn ℝ 1 (msDF s₁ s₂) (Ioi 0 ×ˢ (univ : Set Vec)) :=
  ((msFF_regular h₁ h₂).mono (show Ioi 0 ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace from fun p hp => show 0 ≤ p.1 from hp.1.le)).add (ContDiffOn.sum (fun b _ => (msSq_regular h₁ h₂ b).moment_regular RVM.contDiff_velocity))
lemma msDE_differential_bound_before (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H)
    {T : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x : Vec,
    fderiv ℝ (msDE s₁ s₂) (t,x) (1,0)+RVM.divergence (fun y => msDF s₁ s₂ (t,y)) x ≤ C*msDE s₁ s₂ (t,x) := by
  classical
  choose C hC hc using fun b => species_difference_estimate h₁ h₂ b hT hTH
  refine ⟨∑ b,C b, Finset.sum_nonneg (fun b _ => hC b),?_⟩
  intro t ht x
  have nh : Ioi (0:ℝ) ×ˢ (univ : Set Vec) ∈ 𝓝 (t,x) := (isOpen_Ioi.prod (isOpen_univ (X:=Vec))).mem_nhds (x:=(t,x)) ⟨ht.1,mem_univ _⟩
  have nh' : fieldHalfSpace ∈ 𝓝 (t,x) := mem_of_superset nh (fun p hp => show 0 ≤ p.1 from hp.1.le)
  have hf : DifferentiableAt ℝ (msFE s₁ s₂) (t,x) := ((msFE_regular h₁ h₂).contDiffAt nh').differentiableAt (by simp)
  have hft : DifferentiableAt ℝ (fun r => msFE s₁ s₂ (r,x)) t := hf.comp (f := fun r : ℝ => (r,x)) t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hfx : DifferentiableAt ℝ (fun y => msFF s₁ s₂ (t,y)) x := (((msFF_regular h₁ h₂).contDiffAt nh').differentiableAt (by simp)).comp (f := fun y : Vec => (t,y)) x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hpt (b : ι) : DifferentiableAt ℝ (fun r => msPN s₁ s₂ b (r,x)) t :=
    ((((msSq_regular h₁ h₂ b).moment_regular (w:=fun _ => (1:ℝ)) contDiff_const).contDiffAt nh).differentiableAt (by simp)).comp (f := fun r : ℝ => (r,x)) t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hpx (b : ι) : DifferentiableAt ℝ (fun y => msPF s₁ s₂ b (t,y)) x :=
    ((((msSq_regular h₁ h₂ b).moment_regular RVM.contDiff_velocity).contDiffAt nh).differentiableAt (by simp)).comp (f := fun y : Vec => (t,y)) x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hm := ms_difference_maxwell_local_before h₁ h₂ ht.1 (ht.2.trans_le hTH) x
  have hj : current σ (fun b z => s₁.f b (t,z)) x-current σ (fun b z => s₂.f b (t,z)) x = ∑ b, σ.weight b • msDJ s₁ s₂ b t x := by simp [current,msDJ,RVM.current,smul_sub,Finset.sum_sub_distrib] <;> rfl
  change _ + _ = -RVM.dot _ _ at hm
  rw [hj,RVM.dot_eq_inner,inner_sum] at hm
  simp only [real_inner_smul_right,←RVM.dot_eq_inner] at hm
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => hc b t ht x)
  have hb : (∑ b, C b * (msFE s₁ s₂ (t,x)+msPN s₁ s₂ b (t,x))) ≤ (∑ b,C b)*msDE s₁ s₂ (t,x) := by
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro b _
    apply mul_le_mul_of_nonneg_left _ (hC b); unfold msDE; gcongr
    exact Finset.single_le_sum (fun i _ => msPN_nonneg i _) (Finset.mem_univ b)
  rw [← RVM.deriv_time_slice (((msDE_regular h₁ h₂).contDiffAt nh).differentiableAt (by simp))]
  change deriv ((fun r => msFE s₁ s₂ (r,x)) + fun r => ∑ b, msPN s₁ s₂ b (r,x)) t + RVM.divergence (fun y => msFF s₁ s₂ (t,y) + ∑ b, msPF s₁ s₂ b (t,y)) x ≤ _
  rw [deriv_add hft (DifferentiableAt.fun_sum (fun b _ => hpt b)),deriv_fun_sum (fun b _ => hpt b), RVM.divergence_add hfx (DifferentiableAt.fun_sum (u := Finset.univ) (fun b _ => hpx b))]
  have hhdiv := divergence_finsum (fun _ : ι => (1:ℝ)) hpx
  simp only [one_smul,one_mul] at hhdiv; rw [hhdiv]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh
  change _ + _ = _ at hm
  apply le_trans _ hb
  dsimp only [msFE,msFF] at *
  change _ - (∑ b, σ.weight b * RVM.dot _ (msDJ s₁ s₂ b t x)) ≤ _ at hh
  change deriv (fun r => msFE s₁ s₂ (r,x)) t + RVM.divergence (fun y => msFF s₁ s₂ (t,y)) x = _ at hm
  change (∑ i, deriv (fun r => msPN s₁ s₂ i (r,x)) t) + (∑ i, RVM.divergence (fun y => msPF s₁ s₂ i (t,y)) x) - _ ≤ _ at hh
  dsimp only [msFE,msFF] at hm
  linarith only [hh, hm]

end
end OAI.RVMS

end

section
-- generalized from OpenAI OAI.RVM, openai/math@3344da5
namespace OAI.RVMS
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace
variable {ι : Type} [Fintype ι] {σ : Species ι} {H : ℝ} {s₁ s₂ : Solution ι}
lemma msDE_vanish (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H)
    (he : RVM.TimeContinuousL2 (s₁.E-s₂.E)) (hb : RVM.TimeContinuousL2 (s₁.B-s₂.B))
    {T : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) (hz : ∀ x, msDE s₁ s₂ (0,x)=0) :
    ∀ x, msDE s₁ s₂ (T,x)=0 := by
  classical
  obtain ⟨C,hC,hineq⟩ := msDE_differential_bound_before h₁ h₂ hT hTH
  have hiP (t : ℝ) (ht : 0 ≤ t) (b : ι) : Integrable (fun x : Vec => msPN s₁ s₂ b (t,x)) :=
    (msSq_regular h₁ h₂ b).spatial_moment_integrable continuous_const ht
  have hiF (t : ℝ) (ht : 0 ≤ t) : Integrable (fun x : Vec => msFE s₁ s₂ (t,x)) :=
    ((he.integrable_norm_sq ht).add (hb.integrable_norm_sq ht)).div_const 2
  apply RVM.local_energy_inequality_vanishes hC hT (msDE_regular h₁ h₂) (msDF_regular h₁ h₂) _ _ _ _ _ hineq hz
  · apply ((msFE_regular h₁ h₂).continuousOn.mono (show Icc 0 T ×ˢ (univ : Set Vec) ⊆ fieldHalfSpace from fun p hp => hp.1.1)).add
    exact continuousOn_finsetSum _ (fun b _ => (msSq_regular h₁ h₂ b).moment_continuous_slab continuous_const hT)
  · intro t ht x; unfold msDE; exact add_nonneg (by unfold msFE; positivity) (Finset.sum_nonneg fun b _ => msPN_nonneg b _)
  · intro t ht; exact (hiF t ht.1).add (integrable_finsetSum _ (fun b _ => hiP t ht.1 b))
  · have hF := ((he.continuous_integral_norm_sq.add hb.continuous_integral_norm_sq).div_const 2).mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici (0:ℝ))
    have hP (b : ι) := (msSq_regular h₁ h₂ b).integrated_moment_continuous (w := fun _ => (1:ℝ)) continuous_const hT
    apply (hF.add (continuousOn_finsetSum Finset.univ (fun b _ => hP b))).congr
    intro t ht
    change (∫ x : Vec, msFE s₁ s₂ (t,x) + ∑ b, msPN s₁ s₂ b (t,x)) = _
    rw [integral_add (hiF t ht.1) (integrable_finsetSum _ (fun b _ => hiP t ht.1 b)), integral_finsetSum _ (fun b _ => hiP t ht.1 b)]
    change (∫ x : Vec, (‖(s₁.E-s₂.E) (t,x)‖^2 + ‖(s₁.B-s₂.B) (t,x)‖^2)/2) + _ = _
    rw [integral_div, integral_add (he.integrable_norm_sq ht.1) (hb.integrable_norm_sq ht.1)]; rfl
  · intro t ht x; apply (norm_add_le _ _).trans; apply add_le_add
    · apply (RVM.norm_cross_le _ _).trans; unfold msFE; nlinarith [sq_nonneg (‖s₁.E (t,x)-s₂.E (t,x)‖-‖s₁.B (t,x)-s₂.B (t,x)‖)]
    · apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro b _
      exact (msSq_regular h₁ h₂ b).velocity_flux_bound ht.1.le x (fun v => by dsimp [msSq]; positivity)

lemma msDE_zero_iff_agree (h₁ : ClassicalUpTo σ s₁ H) (h₂ : ClassicalUpTo σ s₂ H)
    {t : ℝ} (ht : 0 ≤ t) (x : Vec) : msDE s₁ s₂ (t,x)=0 ↔
    s₁.E (t,x)=s₂.E (t,x) ∧ s₁.B (t,x)=s₂.B (t,x) ∧ ∀ b v, s₁.f b (t,x,v)=s₂.f b (t,x,v) := by
  classical
  constructor
  · intro hz
    have hF : 0 ≤ msFE s₁ s₂ (t,x) := by unfold msFE; positivity
    have hP := Finset.sum_nonneg (s:=Finset.univ) (fun b _ => msPN_nonneg (s₁:=s₁) (s₂:=s₂) b (t,x))
    unfold msDE at hz
    have hF0 : msFE s₁ s₂ (t,x)=0 := by linarith
    unfold msFE at hF0
    refine ⟨sub_eq_zero.mp (norm_eq_zero.mp ?_),sub_eq_zero.mp (norm_eq_zero.mp ?_),?_⟩
    · nlinarith [sq_nonneg ‖s₁.B (t,x)-s₂.B (t,x)‖]
    · nlinarith [sq_nonneg ‖s₁.E (t,x)-s₂.E (t,x)‖]
    intro b v
    have hle := Finset.single_le_sum (fun i _ => msPN_nonneg (s₁:=s₁) (s₂:=s₂) i (t,x)) (Finset.mem_univ b)
    have hz' : msPN s₁ s₂ b (t,x)=0 := by linarith [msPN_nonneg (s₁:=s₁) (s₂:=s₂) b (t,x)]
    rw [msPN,RVM.particleMoment_one] at hz'
    have hs := (msSq_regular h₁ h₂ b).slice ht x
    have hae := (integral_eq_zero_iff_of_nonneg (fun w : Vec => show 0 ≤ msSq s₁ s₂ b (t,x,w) by unfold msSq; positivity) (hs.1.continuous.integrable_of_hasCompactSupport hs.2)).mp hz'
    have eq := congrFun (Measure.eq_of_ae_eq (μ:=volume) hae hs.1.continuous continuous_const) v
    change (s₁.f b (t,x,v)-s₂.f b (t,x,v))^2/2=0 at eq
    nlinarith [sq_nonneg (s₁.f b (t,x,v)-s₂.f b (t,x,v))]
  · rintro ⟨he,hb,hf⟩; simp [msDE,msFE,msPN,RVM.particleMoment_one,msSq,he,hb,hf]


end
end OAI.RVMS

end

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def moment (a : ι) := P.mass a * P.c
def kappa (a : ι) := P.charge a / (P.mass a * P.c^2)
def weight (a : ι) := P.charge a / P.ε₀
theorem ratio (a : ι) : weight P a / kappa P a = P.mass a * P.c^2 / P.ε₀ := by
  unfold weight kappa
  field_simp [P.charge_ne a,P.mass_pos a |>.ne',P.c_pos.ne',P.ε₀_pos.ne']
theorem ratio_pos (a : ι) : 0 < weight P a / kappa P a := by
  rw [ratio]; exact div_pos (mul_pos (P.mass_pos a) (sq_pos_of_pos P.c_pos)) P.ε₀_pos
theorem velocity_scale (a : ι) (v : Vec) : velocity P a (moment P a • v) = P.c • OAI.RVM.velocity v := by
  have hm := P.mass_pos a
  have hc := P.c_pos
  have h : 0 < P.mass a * P.c := mul_pos hm hc
  simp only [moment,velocity,OAI.RVM.velocity,OAI.RVM.q,norm_smul, Real.norm_eq_abs,abs_of_pos h,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 h.ne'),smul_smul]
  congr 1
  field_simp
  <;> ring
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def fNorm (g : ι → Phase → ℝ) (a : ι) (z : Phase) := (moment P a)^3 * g a (z.1,moment P a • z.2)
theorem jac {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℝ) (h : 0 < r) (g : Vec → F) : (r^3) • (∫ p : Vec, g (r • p)) = ∫ p, g p := by
  rw [Measure.integral_comp_smul_of_nonneg volume g r (hR := h.le)]
  simp [Vec, smul_smul, h.ne']
theorem rho (g : ι → Phase → ℝ) (x : Vec) : (∑ a, weight P a * ∫ v : Vec, fNorm P g a (x,v)) = chargeDensity P g x / P.ε₀ := by
  rw [chargeDensity, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
  unfold fNorm; rw [integral_const_mul]
  rw [show (moment P a)^3 * (∫ v : Vec, g a (x,moment P a • v)) = _ from jac _ (mul_pos (P.mass_pos a) P.c_pos) (fun v => g a (x,v))]; unfold weight; ring
theorem current (g : ι → Phase → ℝ) (x : Vec) : (P.c * P.ε₀) • (∑ a, weight P a • ∫ v : Vec, fNorm P g a (x,v) • OAI.RVM.velocity v) = currentDensity P g x := by
  rw [currentDensity,Finset.smul_sum]; apply Finset.sum_congr rfl; intro a _
  rw [← jac (moment P a) (mul_pos (P.mass_pos a) P.c_pos) (fun p => g a (x,p) • velocity P a p)]
  simp only [fNorm,velocity_scale, mul_smul, integral_smul,smul_comm (g a _) P.c]
  simp only [smul_smul]
  congr 1; unfold weight; field_simp [P.ε₀_pos.ne']
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def species : OAI.RVMS.Species ι := ⟨kappa P,weight P,fun a => div_ne_zero (P.charge_ne a) (mul_ne_zero (P.mass_pos a).ne' (pow_ne_zero _ P.c_pos.ne')),fun a => div_ne_zero (P.charge_ne a) P.ε₀_pos.ne', ratio_pos P⟩
def datum (d : Datum ι) : OAI.RVMS.Datum ι := ⟨fNorm P d.f₀,d.E₀,fun x => P.c • d.B₀ x⟩
def phaseEquiv (r : ℝ) (hr : r ≠ 0) : Phase ≃ₜ Phase := (Homeomorph.refl Vec).prodCongr (Homeomorph.smul (Units.mk0 r hr))
theorem partial_mul (g : Vec → ℝ) (a : ℝ) (x : Vec) (i) : partialDeriv (fun y => a * g y) x i = a * partialDeriv g x i := by
  unfold partialDeriv; change fderiv ℝ (a • g) x _ = _; rw [fderiv_const_smul_field]; rfl
theorem div_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : divergence (fun y => b • F y) x = b * divergence F x := by
  unfold divergence; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply partial_mul
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def normSol (s : Solution ι) : OAI.RVMS.Solution ι where
  f a z := (moment P a)^3 * s.f a (P.c⁻¹ * z.1,z.2.1,moment P a • z.2.2)
  E z := s.E (P.c⁻¹ * z.1,z.2)
  B z := P.c • s.B (P.c⁻¹ * z.1,z.2)
theorem hm (a : ι) : 0 < moment P a := mul_pos (P.mass_pos a) P.c_pos
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
open scoped Pointwise
noncomputable section
theorem DT {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (a b t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) : derivWithin (fun u => b • f (a*u)) (Ici 0) t = (b*a) • derivWithin f (Ici 0) (a*t) := by
  have hs : a • (Ici (0:ℝ)) = Ici 0 := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; exact mul_nonneg ha.le hy
    · intro hx; exact ⟨x/a,div_nonneg hx ha.le, by change a*(x/a)=x; field_simp⟩
  change derivWithin (b • (fun u => f (a • u))) _ _ = _
  rw [derivWithin_const_smul_field]; unfold derivWithin; rw [fderivWithin_comp_smul a (uniqueDiffOn_Ici _ t ht),hs]; simp [smul_smul]
theorem DP (g : Vec → ℝ) (a b : ℝ) (x : Vec) (i) : partialDeriv (fun y => b * g (a • y)) x i = (b*a) * partialDeriv g (a • x) i := by
  rw [partial_mul]; unfold partialDeriv; rw [fderiv_comp_smul]; simp [mul_assoc]
theorem curl_scale (F : Vec → Vec) (b : ℝ) (x : Vec) : curl (fun y => b • F y) x = b • curl F x := by
  ext i; fin_cases i <;> simp [curl,PiLp.smul_apply,partial_mul,mul_sub]
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
def vr (s : Solution ι) (a : ι) (t : ℝ) (x p : Vec) := derivWithin (fun u => s.f a (u,x,p)) (Ici 0) t + (∑ i, velocity P a p i * partialDeriv (fun y => s.f a (t,y,p)) x i) + P.charge a * (∑ i, (s.E (t,x) + cross (velocity P a p) (s.B (t,x))) i * partialDeriv (fun w => s.f a (t,x,w)) p i)
def vn (s : OAI.RVMS.Solution ι) (a : ι) (t : ℝ) (x p : Vec) := derivWithin (fun u => s.f a (u,x,p)) (Ici 0) t + (∑ i, OAI.RVM.velocity p i * partialDeriv (fun y => s.f a (t,y,p)) x i) + (∑ i, (kappa P a • (s.E (t,x) + cross (OAI.RVM.velocity p) (s.B (t,x)))) i * partialDeriv (fun w => s.f a (t,x,w)) p i)
theorem cross_shift (a : ℝ) (u b : Vec) : cross (a • u) b = cross u (a • b) := by ext i; fin_cases i <;> simp [cross,PiLp.smul_apply] <;> ring
theorem vr_scale (s : Solution ι) (a : ι) (t : ℝ) (ht : 0 ≤ t) (x p : Vec) : vn P (normSol P s) a t x p = ((moment P a)^3 * P.c⁻¹) * vr P s a (P.c⁻¹*t) x (moment P a • p) := by
  unfold vn vr normSol; dsimp only
  rw [show derivWithin (fun u => moment P a ^ 3 * s.f a (P.c⁻¹*u,x,moment P a • p)) (Ici 0) t = _ from DT (fun u => s.f a (u,x,moment P a • p)) _ _ t (inv_pos.mpr P.c_pos) ht,velocity_scale,cross_shift]
  have hp (i : Fin 3) := DP (fun w => s.f a (P.c⁻¹*t,x,w)) (moment P a) ((moment P a)^3) p i
  simp only [hp,partial_mul,PiLp.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  congr 1
  · congr 1; apply Finset.sum_congr rfl; intro i _; field_simp [P.c_pos.ne']
  · apply Finset.sum_congr rfl; intro i _; unfold kappa moment; field_simp [P.c_pos.ne',(P.mass_pos a).ne']
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
noncomputable section
variable {ι : Type} [Fintype ι] (P : Plasma ι)
theorem amp (e b j : Vec) : (P.c⁻¹ • e - P.c • b = -j) ↔ (b = P.μ₀ • ((P.c*P.ε₀) • j) + (P.μ₀ * P.ε₀) • e) := by
  have hm : P.μ₀ * P.ε₀ = P.c⁻¹ * P.c⁻¹ := by field_simp [P.c_pos.ne']; nlinarith [P.maxwell_const]
  have hj : P.μ₀ * (P.c * P.ε₀) = P.c⁻¹ := by rw [mul_left_comm,hm]; field_simp
  rw [smul_smul,hj,hm]; constructor
  · intro h; have hh := congrArg (P.c⁻¹ • ·) h
    simp only [smul_sub,smul_neg,smul_smul,inv_mul_cancel₀ P.c_pos.ne',one_smul] at hh; abel_nf at *; linear_combination (norm := abel) -hh
  · rintro rfl; simp [smul_add,smul_smul,P.c_pos.ne']
theorem far (b e : Vec) : (b + e = 0) ↔ (e = -b) := by rw [eq_neg_iff_add_eq_zero,add_comm]
theorem point (s : Solution ι) (t : ℝ) (ht : 0 ≤ t) :
  (let n := normSol P s; (∀ a x v, vn P n a t x v = 0) ∧
  (∀ x, derivWithin (fun u => n.E (u,x)) (Ici 0) t - curl (fun y => n.B (t,y)) x = - OAI.RVMS.current (species P) (fun a z => n.f a (t,z)) x) ∧
  (∀ x, derivWithin (fun u => n.B (u,x)) (Ici 0) t + curl (fun y => n.E (t,y)) x = 0) ∧
  (∀ x, divergence (fun y => n.E (t,y)) x = OAI.RVMS.rho (species P) (fun a z => n.f a (t,z)) x) ∧
  (∀ x, divergence (fun y => n.B (t,y)) x = 0)) ↔
  (let u := P.c⁻¹*t; (∀ a x p, vr P s a u x p = 0) ∧
  (∀ x, curl (fun y => s.B (u,y)) x = P.μ₀ • currentDensity P (fun a z => s.f a (u,z)) x + (P.μ₀*P.ε₀) • derivWithin (fun t' => s.E (t',x)) (Ici 0) u) ∧
  (∀ x, curl (fun y => s.E (u,y)) x = -derivWithin (fun t' => s.B (t',x)) (Ici 0) u) ∧
  (∀ x, divergence (fun y => s.E (u,y)) x = chargeDensity P (fun a z => s.f a (u,z)) x / P.ε₀) ∧
  (∀ x, divergence (fun y => s.B (u,y)) x = 0)) := by
  dsimp only
  apply and_congr
  · simp only [vr_scale P s _ t ht,mul_eq_zero]
    constructor
    · intro h a x p; simpa [smul_smul,(hm P a).ne',P.c_pos.ne'] using h a x ((moment P a)⁻¹ • p)
    · intro h a x p; exact Or.inr (h _ _ _)
  apply and_congr
  · apply forall_congr'; intro x
    have h := DT (fun u => s.E (u,x)) P.c⁻¹ 1 t (inv_pos.mpr P.c_pos) ht
    simp only [one_smul,one_mul] at h
    simp only [normSol,curl_scale,h]; rw [← current P]; apply amp
  apply and_congr
  · apply forall_congr'; intro x; simp only [normSol]; rw [DT (fun u => s.B (u,x)) _ _ t (inv_pos.mpr P.c_pos) ht,mul_inv_cancel₀ P.c_pos.ne',one_smul]; apply far
  apply and_congr
  · apply forall_congr'; intro x; rw [← rho P]; rfl
  · simp [normSol,div_scale,P.c_pos.ne']
end
end MSUnits

namespace MSUnits
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
open MeasureTheory Set
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι]
theorem smooth_field {F : Field} {S U : Set ℝ} {n : WithTop ℕ∞} (a b : ℝ) (hmap : MapsTo (fun t => a*t) S U) (h : ContDiffOn ℝ n F {z | z.1 ∈ U}) : ContDiffOn ℝ n (fun z : ℝ × Vec => b • F (a*z.1,z.2)) {z | z.1 ∈ S} := by
  apply ContDiffOn.const_smul; apply h.comp (f := fun z : ℝ × Vec => (a*z.1,z.2)) _ (fun _ hz => hmap (show _ ∈ S from hz)); exact ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
theorem smooth_f {f : Density} {S U : Set ℝ} {n : WithTop ℕ∞} (a b r : ℝ) (hmap : MapsTo (fun t => a*t) S U) (h : ContDiffOn ℝ n f {z | z.1 ∈ U}) : ContDiffOn ℝ n (fun z : ℝ × Phase => b * f (a*z.1,z.2.1,r • z.2.2)) {z | z.1 ∈ S} := by
  apply contDiffOn_const.mul; apply h.comp (f := fun z : ℝ × Phase => (a*z.1,z.2.1,r • z.2.2)) _ (fun _ hz => hmap (show _ ∈ S from hz)); apply ContDiff.contDiffOn; fun_prop
end
end MSUnits

namespace OAI.RVM
open Filter Set
open scoped Topology ContDiff
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma c1cut {τ H : ℝ} (hτ : τ < H) {F : ℝ × X → W}
    (hF : ContDiffOn ℝ 1 F {p | p.1 ∈ Icc 0 H}) :
    ContDiffOn ℝ 1 (upperTimeExtend τ H F) {p | 0 ≤ p.1} := by
  intro p hp
  by_cases hpt : p.1 < H
  · have hlocal : {q : ℝ × X | q.1 ∈ Icc 0 H} ∈ 𝓝[{q | 0 ≤ q.1}] p := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_fst continuous_const).mem_nhds hpt),
        self_mem_nhdsWithin] with q hq hq0
      exact ⟨hq0,hq.le⟩
    exact ((((contDiff_upperTimeCut τ H).of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).comp contDiff_fst).contDiffAt.contDiffWithinAt).smul
      ((hF p ⟨hp,hpt.le⟩).mono_of_mem_nhdsWithin hlocal)
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (upperTimeExtend_eventually_zero hτ F (show (τ+H)/2 < p.1 by linarith))).contDiffWithinAt
end OAI.RVM
namespace PhysDifference
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set MSUnits
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι]
private def L (F : Field) (U : ℝ) := ∃ G : ℝ → Lp Vec 2 (volume : Measure Vec), ContinuousOn G (Icc 0 U) ∧ ∀ t ∈ Icc 0 U, (G t : Vec → Vec) =ᵐ[volume] fun x => F (t,x)
private theorem sl2 {F U} (h : L F U) (P : Plasma ι) (b : ℝ) : L (fun z => b • F (P.c⁻¹ * z.1,z.2)) (P.c*U) := by
  obtain ⟨G,hG,he⟩ := h
  have hm : MapsTo (fun t => P.c⁻¹*t) (Icc 0 (P.c*U)) (Icc 0 U) := by
    intro t ht; refine ⟨mul_nonneg (inv_pos.mpr P.c_pos).le ht.1,?_⟩
    simpa [← mul_assoc,P.c_pos.ne'] using mul_le_mul_of_nonneg_left ht.2 (inv_pos.mpr P.c_pos).le
  refine ⟨fun t => b • G (P.c⁻¹*t), (hG.comp (continuous_const.mul continuous_id).continuousOn hm).const_smul b,?_⟩
  intro t ht; filter_upwards [Lp.coeFn_smul b (G (P.c⁻¹*t)), he _ (hm ht)] with x h h'; rw [h]; simp [h']
private theorem pack (P : Plasma ι) (s : Solution ι) {U t : ℝ} (ht : 0 ≤ t) (hU : t < U)
    (hf : ∀ i, ContDiffOn ℝ 1 (s.f i) (densitySlab U)) (hE : ContDiffOn ℝ 1 s.E (fieldSlab U))
    (hB : ContDiffOn ℝ 1 s.B (fieldSlab U)) (he : L s.E U) (hb : L s.B U)
    (hk : ∃ K : Set Phase, IsCompact K ∧ ∀ i r, r ∈ Icc 0 U → tsupport (fun z => s.f i (r,z)) ⊆ K)
    (eqn : OAI.RVMS.EquationsBefore (species P) (normSol P s) (P.c*U)) :
    let q := OAI.RVMS.msCutoff (P.c*t) (P.c*U) (normSol P s)
    OAI.RVMS.ClassicalUpTo (species P) q (P.c*t) ∧ OAI.RVM.TimeContinuousL2 q.E ∧ OAI.RVM.TimeContinuousL2 q.B := by
  dsimp only
  have htU := mul_lt_mul_of_pos_left hU P.c_pos
  have hU0 := mul_nonneg P.c_pos.le (ht.trans hU.le)
  have hm' : MapsTo (fun t => P.c⁻¹*t) (Icc 0 (P.c*U)) (Icc 0 U) := by
    intro r hr; refine ⟨mul_nonneg (inv_pos.mpr P.c_pos).le hr.1,?_⟩
    simpa [← mul_assoc,P.c_pos.ne'] using mul_le_mul_of_nonneg_left hr.2 (inv_pos.mpr P.c_pos).le
  have eL := sl2 he P 1; simp only [one_smul] at eL
  refine ⟨⟨fun i => OAI.RVM.c1cut htU (smooth_f _ _ _ hm' (hf i)),?_, OAI.RVM.c1cut htU (smooth_field _ _ hm' hB),?_,OAI.RVMS.msCutoff_equations htU eqn⟩, OAI.RVM.timeContinuousL2_upperTimeExtend htU hU0 eL, OAI.RVM.timeContinuousL2_upperTimeExtend htU hU0 (sl2 hb P P.c)⟩
  · have hh := smooth_field _ 1 hm' hE; simp only [one_smul] at hh; exact OAI.RVM.c1cut htU hh
  · obtain ⟨K,hK,hk⟩ := hk
    let e (i : ι) := phaseEquiv (moment P i) (hm P i).ne'
    intro T _; refine ⟨⋃ i, (e i) ⁻¹' K, isCompact_iUnion fun i => (e i).isCompact_preimage.mpr hK,?_⟩
    intro i r hr; apply Subset.trans _ (subset_iUnion (fun j => (e j) ⁻¹' K) i)
    apply closure_minimal _ (hK.isClosed.preimage (e i).continuous)
    intro z hz; by_cases hu : r ≤ P.c*U
    · apply hk i _ (hm' ⟨hr.1,hu⟩); apply subset_closure; intro hh; apply hz
      change s.f i (_,z.1,moment P i • z.2) = 0 at hh
      change OAI.RVM.upperTimeCut _ _ r • ((moment P i)^3 * s.f i (_,z.1,moment P i • z.2)) = 0
      rw [hh,mul_zero,smul_zero]
    · exfalso; apply hz; simp [OAI.RVMS.msCutoff,OAI.RVM.upperTimeExtend,OAI.RVM.upperTimeCut_zero htU (show (P.c*t+P.c*U)/2 ≤ r by linarith)]
end
end PhysDifference
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MSUnits MeasureTheory Set
open scoped ContDiff
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1.H1 := by
  intro ι _ P d _ L A s b U V t hs hb ht hU hV x
  let cut (v : Solution ι) (W : ℝ) := OAI.RVMS.msCutoff (P.c*t) (P.c*W) (normSol P v)
  have pk (v : Solution ι) (W : ℝ) (hv : A v W) (hw : t < W) :
      OAI.RVMS.ClassicalUpTo (species P) (cut v W) (P.c*t) ∧ OAI.RVM.TimeContinuousL2 (cut v W).E ∧ OAI.RVM.TimeContinuousL2 (cut v W).B := by
    obtain ⟨f,E,B,_,e,b,K,h,rest⟩ := hv
    apply PhysDifference.pack P v ht hw f E B e b K
    intro r hr hrW; apply (point P v r hr).mpr
    apply h _ (mul_nonneg (inv_pos.mpr P.c_pos).le hr)
    simpa [← mul_assoc,P.c_pos.ne'] using mul_lt_mul_of_pos_left hrW (inv_pos.mpr P.c_pos)
  have p1 := pk s U hs hU
  have p2 := pk b V hb hV
  have nt := mul_nonneg P.c_pos.le ht
  have init (v : Solution ι) (W : ℝ) (hv : A v W) (hw : t < W) :
      (∀ i z, (cut v W).f i (0,z) = (datum P d).f₀ i z) ∧
      (∀ y, (cut v W).E (0,y) = (datum P d).E₀ y) ∧ ∀ y, (cut v W).B (0,y) = (datum P d).B₀ y := by
    obtain ⟨_,_,_,_,_,_,_,_,f,e,b⟩ := hv
    have h := OAI.RVMS.msCutoff_eq (mul_lt_mul_of_pos_left hw P.c_pos) nt (normSol P v)
    exact ⟨fun i z => (h.1 i z).trans (by simp [normSol,datum,fNorm,f]),fun y => (h.2.1 y).trans (by simp [normSol,datum,e]),fun y => (h.2.2 y).trans (by simp [normSol,datum,b])⟩
  have i1 := init s U hs hU
  have i2 := init b V hb hV
  have zero (y : Vec) : OAI.RVMS.msDE (cut s U) (cut b V) (0,y)=0 :=
    (OAI.RVMS.msDE_zero_iff_agree p1.1 p2.1 le_rfl y).mpr ⟨(i1.2.1 y).trans (i2.2.1 y).symm,(i1.2.2 y).trans (i2.2.2 y).symm,fun i v => (i1.1 i _).trans (i2.1 i _).symm⟩
  have eq := (OAI.RVMS.msDE_zero_iff_agree p1.1 p2.1 nt x).mp (OAI.RVMS.msDE_vanish p1.1 p2.1 (p1.2.1.sub p2.2.1) (p1.2.2.sub p2.2.2) nt le_rfl zero x)
  have a1 := OAI.RVMS.msCutoff_eq (mul_lt_mul_of_pos_left hU P.c_pos) (le_refl (P.c*t)) (normSol P s)
  have a2 := OAI.RVMS.msCutoff_eq (mul_lt_mul_of_pos_left hV P.c_pos) (le_refl (P.c*t)) (normSol P b)
  have e : s.E (t,x) = b.E (t,x) := by simpa [normSol,← mul_assoc,P.c_pos.ne'] using (a1.2.1 x).symm.trans (eq.1.trans (a2.2.1 x))
  have m := congrArg (P.c⁻¹ • ·) ((a1.2.2 x).symm.trans (eq.2.1.trans (a2.2.2 x)))
  simp [normSol,smul_smul,← mul_assoc,P.c_pos.ne'] at m
  have f (i : ι) (v : Vec) : s.f i (t,x,v) = b.f i (t,x,v) := by
    let u := (moment P i)⁻¹ • v
    have h := (a1.1 i (x,u)).symm.trans ((eq.2.2 i u).trans (a2.1 i (x,u)))
    simpa [normSol,u,smul_smul,← mul_assoc,P.c_pos.ne',(hm P i).ne'] using h
  simp [f,e,m]

end OMAProof.Leaf_R1_H2_R1_H1


/-! ### Step R1.H2.R1.H2 (merged upstream proof, inlined) -/
namespace OMAProof.Leaf_R1_H2_R1_H2

open MeasureTheory
open scoped BigOperators

theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1.H2 := by
  intro ι _ e b g hc hInt hzero
  let I (i : ι) : ℝ := ∫ v, g i v ^ 2
  have hI (i : ι) : 0 ≤ I i := integral_nonneg fun v => sq_nonneg (g i v)
  have hs : 0 ≤ ∑ i, I i := Finset.sum_nonneg fun i _ => hI i
  change ‖e‖ ^ 2 + ‖b‖ ^ 2 + (∑ i, I i) = 0 at hzero
  have he : ‖e‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖b‖]) (sq_nonneg _)
  have hb : ‖b‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖e‖]) (sq_nonneg _)
  have hsum : (∑ i, I i) = 0 := by linarith
  refine ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp he), norm_eq_zero.mp (sq_eq_zero_iff.mp hb), ?_⟩
  intro i v
  have hle : I i ≤ ∑ j, I j :=
    Finset.single_le_sum (fun j _ => hI j) (Finset.mem_univ i)
  have hIi : I i = 0 := le_antisymm (hsum ▸ hle) (hI i)
  have hae := (integral_eq_zero_iff_of_nonneg (fun v => sq_nonneg (g i v)) (hInt i)).mp hIi
  have heq : (fun v => g i v ^ 2) = (fun _ => (0 : ℝ)) :=
    (((hc i).pow 2).ae_eq_iff_eq volume continuous_const).mp hae
  exact sq_eq_zero_iff.mp (congrFun heq v)

end OMAProof.Leaf_R1_H2_R1_H2

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean, 303 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.lean, 499 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean, 488 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.lean, 425 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  sorry

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.leaf_main_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.leaf_main_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean, 495 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean, 490 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.lean, 105 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  sorry

/-- Leaf with a merged upstream proof (proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean, 485 KiB), not inlined here. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  sorry

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1_H2_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.leaf_main_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H4 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H1_R1_H4.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H3 OMAProof.step_R1_H1_R1_H1_R1_H1_R1_H4

/-- OPEN leaf (no merged proof upstream): step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  sorry

/-- OPEN leaf (no merged proof upstream): step R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2 with the bounded term g removed. -/
theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_core : OMAProof.ResonantCore.H2core := by
  sorry

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMAProof.ResonantCore.h2_of_core OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_core

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2.leaf_main

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2


/-! ### Step R1.H1.R1.H1.R1.H2.R1.H2 (merged upstream; ported in the inherited partial) -/

/-!
# Step H2: no admissible gap sequence of length `k` fits below `H` for large `k`

Fix `M, A > 0` and put `c = min ((1 / (4096 M))^2) (1 / (4 * 1024^2 * A)) > 0`.
If a gap `g ≥ 0` satisfies `1/2 ≤ 1024 M √g + 1024^2 A g (j + 1)`, then one of the two
summands is at least `1/4`. In the first case `√g ≥ 1 / (4096 M)`, so `g ≥ c`; in the second
case `g ≥ 1 / (4 * 1024^2 * A * (j + 1))`. Either way `g ≥ c / (j + 1)`.
Summing over `j < k` and telescoping, `t k - t 0 ≥ c * ∑_{j<k} 1 / (j + 1)`. By divergence
of the harmonic series we may choose `k` with `c * ∑_{j<k} 1/(j+1) > H`, which contradicts
`0 ≤ t 0` and `t k ≤ H`.
-/

namespace OMAProof.VlasovGapH2

/-- A single admissible gap is at least `c / (j + 1)`. -/
lemma gap_lower {M A g : ℝ} (j : ℕ) (hM : 0 < M) (hA : 0 < A) (hg : 0 ≤ g)
    (h : (1 : ℝ) / 2 ≤ 1024 * M * Real.sqrt g + 1024 ^ 2 * A * g * ((j : ℝ) + 1)) :
    min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1) ≤ g := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hc0 : 0 ≤ min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) :=
    le_min (by positivity) (by positivity)
  by_cases h1 : (1 : ℝ) / 4 ≤ 1024 * M * Real.sqrt g
  · have hs : 1 / (4096 * M) ≤ Real.sqrt g := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsq : (1 / (4096 * M)) ^ 2 ≤ g := by
      have h0 : 0 ≤ 1 / (4096 * M) := by positivity
      calc (1 / (4096 * M)) ^ 2 ≤ Real.sqrt g ^ 2 := pow_le_pow_left₀ h0 hs 2
        _ = g := Real.sq_sqrt hg
    calc min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1)
        ≤ min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) := div_le_self hc0 hj
      _ ≤ (1 / (4096 * M)) ^ 2 := min_le_left _ _
      _ ≤ g := hsq
  · have h2 : (1 : ℝ) / 4 ≤ 1024 ^ 2 * A * g * ((j : ℝ) + 1) := by linarith
    calc min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1)
        ≤ (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hj0.le
      _ ≤ g := by
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith

end OMAProof.VlasovGapH2

open OMAProof.VlasovGapH2 in
theorem preleg_ported_OMA_solution_1 :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro M A H hM hA
  set c := min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (H / c)).exists
  refine ⟨k, fun t ht0 htk hcost => ?_⟩
  beta_reduce at hcost
  have hsum : ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) ≤ t k - t 0 := by
    rw [← Finset.sum_range_sub t k]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨h0, h1⟩ := hcost j (Finset.mem_range.1 hj)
    exact gap_lower j hM hA h0 h1
  have heq : ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) =
      c * ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlt := (div_lt_iff₀ hcpos).1 hk
  nlinarith

theorem OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.H2 :=
  preleg_ported_OMA_solution_1

theorem OMAProof.step_R1_H1_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1.H2 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.main OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMAProof.step_R1_H1_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H1_R1_H2

theorem OMAProof.step_R1_H1_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H2 :=
  OMAProof.Leaf_R1_H1_R1_H2.leaf_main

theorem OMAProof.step_R1_H1_R1_H3 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.H3 :=
  OMAProof.Leaf_R1_H1_R1_H3.leaf_main

theorem OMAProof.step_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1.H1 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1.main OMAProof.step_R1_H1_R1_H1 OMAProof.step_R1_H1_R1_H2 OMAProof.step_R1_H1_R1_H3

theorem OMAProof.step_R1_H2_R1_H1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1.H1 :=
  OMAProof.Leaf_R1_H2_R1_H1.leaf_main

theorem OMAProof.step_R1_H2_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1.H2 :=
  OMAProof.Leaf_R1_H2_R1_H2.leaf_main

theorem OMAProof.step_R1_H2 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1.H2 :=
  OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H2_R1.main OMAProof.step_R1_H2_R1_H1 OMAProof.step_R1_H2_R1_H2


/-! ## Uniqueness half of the target, fully proved

Every lemma used below (reduction R1.H2.R1 and both of its leaves) is inlined in this file with its proof. -/
section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations Set Filter MeasureTheory
open scoped Topology ContDiff

/-- Two classical solutions with the same admissible datum agree at all nonnegative times. -/
theorem OMAProof.classical_unique :
    ∀ (ι : Type) [Fintype ι] (P : Plasma ι) (d : Datum ι), Admissible P d →
      ∀ s s' : Solution ι, Classical P d s → Classical P d s' → SameNonnegativeTime s s' := by
  intro ι _ P d hd s b hc hb t ht
  have un := OMAProof.step_R1_H2 ι P d hd
  let V := t + 1
  have hv : t < V := by dsimp [V]; linarith
  apply un s b V V t _ _ ht hv hv
  case _ =>
    obtain ⟨f,e,b',p,⟨L,hL,rL⟩,⟨M,hM,rM⟩,k,q,i,j,u⟩ := hc
    exact ⟨fun α => (f α).mono (fun _ h => h.1),e.mono (fun _ h => h.1),b'.mono (fun _ h => h.1),fun α r hr => p α r hr.1,
      ⟨L,hL.mono Icc_subset_Ici_self,fun r hr => rL r hr.1⟩,⟨M,hM.mono Icc_subset_Ici_self,fun r hr => rM r hr.1⟩,k V (ht.trans hv.le),fun r hr _ => q r hr,i,j,u⟩
  case _ =>
    obtain ⟨f,e,b',p,⟨L,hL,rL⟩,⟨M,hM,rM⟩,k,q,i,j,u⟩ := hb
    exact ⟨fun α => (f α).mono (fun _ h => h.1),e.mono (fun _ h => h.1),b'.mono (fun _ h => h.1),fun α r hr => p α r hr.1,
      ⟨L,hL.mono Icc_subset_Ici_self,fun r hr => rL r hr.1⟩,⟨M,hM.mono Icc_subset_Ici_self,fun r hr => rM r hr.1⟩,k V (ht.trans hv.le),fun r hr _ => q r hr,i,j,u⟩

end


theorem OMA.solution : type_of% @OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations.main := by
  exact OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1.main OMAProof.step_R1_H1 OMAProof.step_R1_H2
