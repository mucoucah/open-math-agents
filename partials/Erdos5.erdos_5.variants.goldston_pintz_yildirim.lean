import FormalConjectures.ErdosProblems.«5»
import Mathlib

/-!
CREDIT:
1. OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1: adapted from
   reductions/Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.lean by @dk8827 (PR #2509).
2. OAI.LargePrimeGaps (Bombieri-Vinogradov via Siegel-Walfisz): adapted from
   proofs/Erdos5.erdos_5.variants.hildebrand_maier.R1.H1.R1.H1.R1.H1.lean by Banana Bae,
   from OpenAI, openai/math commit 3344da59991ed94f9ba711217b29c1d760badfa6,
   OAI.NumberTheory.PrimeGaps (Apache-2.0).
3. MaynardH2 (Maynard-Tao multidimensional sieve for admissible affine progressions):
   adapted from proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean and
   reductions/Erdos6.erdos_6.variants.decreasing.R1.lean,
   reductions/Erdos6.erdos_6.variants.decreasing.R1.H1.R1.lean by @mucoucah (bounded_range).
-/

alias z0 := mul_le_mul_of_nonneg_left
alias z1 := mul_le_mul_of_nonneg_right
alias z2 := Finset.sum_le_sum_of_subset_of_nonneg
alias z3 := Real.rpow_le_rpow_of_exponent_le
alias z4 := Finset.sum_congr
alias z5 := Finset.sum_le_sum
alias z6 := Nat.cast_nonneg
alias z7 := ArithmeticFunction.vonMangoldt_nonneg
alias z8 := Finset.mem_filter
alias z9 := Finset.mem_Icc
alias za := Finset.mem_Ico
alias zb := Finset.mem_Ioc
alias zc := Finset.mem_range
alias zd := div_le_div_of_nonneg_right
alias ze := div_le_div_of_nonneg_left
alias zf := Finset.sum_nonneg
alias zg := Real.rpow_nonneg
alias zh := Real.sqrt_nonneg
namespace OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1
open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius
lemma r2 {x : ℝ} (hx : 0<x) : Real.log x≤√x:=by
  have h : 0 < √x / 2 := by positivity
  have heq : Real.log (√x / 2)=Real.log x / 2 - Real.log 2:=by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h,heq,Real.log_two_lt_d9]
lemma r1 {x : ℝ} (hx : 256≤x) :
    x / (4*Real.log x)≤(Nat.primeCounting ⌊x⌋₊ : ℝ):=by
  have hx1 : 1 < x := by linarith
  have hL : 0<Real.log x:=Real.log_pos hx1
  have hlogx : Real.log (x+2)≤x / 8:=by
    apply (r2 (by linarith : 0 < x + 2)).trans
    apply Real.sqrt_le_iff.2
    refine ⟨by linarith, ?_⟩
    nlinarith only [hx, mul_nonneg (show 0 ≤ x - 256 by linarith) (show 0 ≤ x by linarith)]
  have hmul := z0 (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ x - 1 by linarith)
  have hnum : x / 4≤(x - 1)*Real.log 2 - Real.log (x+2) :=
    by linarith only [hmul, hlogx, hx]
  calc
    x / (4 * Real.log x) = (x / 4) / Real.log x := by ring
    _≤_:=(zd hnum hL.le).trans (Chebyshev.pi_ge' hx1)
lemma r0 {i : ℕ} (hi : 16≤i) :
    i.nth Nat.Prime≤i ^ 4:=by
  let x : ℝ:=(i : ℝ) ^ 4
  have hir : (16 : ℝ) ≤ i := by exact_mod_cast hi
  have hix : 256≤x:=by
    dsimp [x]
    calc
      _ ≤ (16 : ℝ) ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have hxfloor : ⌊x⌋₊ = i ^ 4 := by rw [show x = ((i ^ 4 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
  have hl0 : 0 < log x := Real.log_pos (by linarith)
  have hsq : √x=(i : ℝ) ^ 2:=by
    rw [show x = ((i : ℝ) ^ 2) ^ 2 by dsimp [x]; ring, Real.sqrt_sq (by positivity)]
  have hlog : log x ≤ (i : ℝ) ^ 2 := hsq ▸ r2 (by linarith : 0 < x)
  have hstart : (i : ℝ)+1≤(i : ℝ) ^ 2 / 4:=by
    nlinarith only [hir, mul_nonneg (show 0 ≤ (i : ℝ) - 16 by linarith) (show 0 ≤ (i : ℝ) by positivity)]
  have hfrac : (i : ℝ) ^ 2 / 4≤x / (4*log x):=by
    apply (le_div_iff₀ (by positivity : 0 < 4 * log x)).2
    calc
      _ = (i : ℝ) ^ 2 * log x := by ring
      _ ≤ (i : ℝ) ^ 2 * (i : ℝ) ^ 2 := z0 hlog (by positivity)
      _ = x := by dsimp [x]; ring
  have hcnt:=hstart.trans (hfrac.trans (r1 hix))
  rw [hxfloor] at hcnt
  have hcard : i + 1 ≤ Nat.primeCounting (i ^ 4) := by exact_mod_cast hcnt
  have h:=Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=i ^ 4+1) (by
    rw [← Nat.primeCounting',← Nat.primeCounting]
    omega : i<Nat.count Nat.Prime (i ^ 4+1))
  omega
lemma r4 (η : ℝ) (hη : 0<η) :
    ∃ (k l : ℕ) (r : ℝ),0<k∧0<l∧0<r∧r<1 / 4 ∧
      0<η+(k : ℝ) / (k+2*l+1)*(2*(2*l+1) / (l+1))*r - 1:=by
  obtain ⟨t,ht⟩:=exists_nat_gt (4 / η+1)
  have ht₀ : (0 : ℝ) < t := by linarith only [ht, div_pos (by norm_num : (0 : ℝ) < 4) hη]
  let u : ℝ:=t / ((t : ℝ)+1)
  have hu₀ : 0 < u := by dsimp only [u]; positivity
  have hu₁ : u < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hs : 4 / ((t : ℝ)+1)<η:=by
    apply (div_lt_iff₀ (by positivity)).2
    have hh := (div_lt_iff₀ hη).1 (show 4 / η < (t : ℝ) + 1 by linarith only [ht])
    simpa only [mul_comm] using hh
  have hgap : (1 - u) = 1 / ((t : ℝ) + 1) := by dsimp only [u]; field_simp; ring
  have hu4 : 1 - u ^ 4≤4*(1 - u):=by
    have hu2 : u ^ 2≤1:=pow_le_one₀ hu₀.le hu₁.le
    have hu3 : u ^ 3≤1:=pow_le_one₀ hu₀.le hu₁.le
    calc
      _ = (1 - u) * (1 + u + u ^ 2 + u ^ 3) := by ring
      _ ≤ _ := by rw [mul_comm 4]; gcongr; linarith only [hu₁, hu2, hu3]
  have hv : u≤(2*(t : ℝ)+1) / (2*((t : ℝ)+1)):=by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht₀]
  have hk : (t : ℝ) ^ 2 / ((t : ℝ) ^ 2+2*t+1)=u ^ 2:=by
    dsimp only [u]
    rw [div_pow]
    congr 1
    ring
  have he : (t : ℝ) ^ 2 / ((t : ℝ) ^ 2+2*t+1) *
      (2*(2*t+1) / (t+1))*(u / 4) =
      u ^ 3*((2*(t : ℝ)+1) / (2*((t : ℝ)+1))):=by
    rw [hk]
    field_simp
    ring
  have hterm:=z0 hv (pow_nonneg hu₀.le 3)
  have hterm' : u ^ 4≤u ^ 3*((2*(t : ℝ)+1) / (2*((t : ℝ)+1))):=by
    rwa [← pow_succ] at hterm
  refine ⟨t ^ 2, t, u / 4, pow_pos (by exact_mod_cast ht₀) _, by exact_mod_cast ht₀, by positivity, by linarith, ?_⟩
  push_cast
  rw [he]
  rw [hgap,← mul_div_assoc] at hu4
  norm_num at hu4
  linarith only [hs,hu4,hterm']
lemma r3 :
    Tendsto (fun N : ℕ => log (3*(N : ℝ)) / log (N : ℝ)) atTop (𝓝 1):=by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => log 3 / log (N : ℝ)) atTop (𝓝 0) :=
    by simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x:=log 3)).mul (tendsto_inv_atTop_zero.comp hlog)
  apply (by simpa using tendsto_const_nhds.add hs :
    Tendsto (fun N : ℕ => 1+log 3 / log (N : ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self (Real.log_pos hN').ne']
  ring
def H1 : Prop :=
  ∀ (η r : ℝ),0<η→η≤1→0<r→r<1 / 4 →
  ∀ k l : ℕ,0<k→0<l →
  let h (N : ℕ) : ℕ:=⌊η*log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ:=(N : ℝ) ^ r
  let T (N : ℕ):=(Icc 1 (h N)).powersetCard k
  let w (N n : ℕ) (S : Finset ℕ) : ℝ :=
    ((∑ d∈(Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a∈S,(n+a)),
        (μ d : ℝ)*(log (R N / d)) ^ (k+l)) / (Nat.factorial (k+l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ:=(N : ℝ)*(h N : ℝ) ^ k*(log (R N)) ^ (k+2*l) *
    (Nat.choose (2*l) l : ℝ) / ((Nat.factorial k : ℝ)*(Nat.factorial (k+2*l) : ℝ))
  Tendsto (fun N => (∑ S∈T N,∑ n∈Ioc N (2*N),w N n S) / C N) atTop (𝓝 1)
def H2 : Prop :=
  ∀ (η r : ℝ),0<η→η≤1→0<r→r<1 / 4 →
  ∀ k l : ℕ,0<k→0<l →
  let h (N : ℕ) : ℕ:=⌊η*log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ:=(N : ℝ) ^ r
  let T (N : ℕ):=(Icc 1 (h N)).powersetCard k
  let w (N n : ℕ) (S : Finset ℕ) : ℝ :=
    ((∑ d∈(Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a∈S,(n+a)),
        (μ d : ℝ)*(log (R N / d)) ^ (k+l)) / (Nat.factorial (k+l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ:=(N : ℝ)*(h N : ℝ) ^ k*(log (R N)) ^ (k+2*l) *
    (Nat.choose (2*l) l : ℝ) / ((Nat.factorial k : ℝ)*(Nat.factorial (k+2*l) : ℝ))
  Tendsto (fun N => (∑ S∈T N,∑ n∈Ioc N (2*N),
      (∑ a∈Icc 1 (h N) \ S,if (n+a).Prime then log ((n+a : ℕ) : ℝ) else 0) *
         w N n S) / (C N*log (N : ℝ))) atTop (𝓝 η)
def H3 : Prop :=
  ∀ (η r : ℝ),0<η→η≤1→0<r→r<1 / 4 →
  ∀ k l : ℕ,0<k→0<l →
  let h (N : ℕ) : ℕ:=⌊η*log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ:=(N : ℝ) ^ r
  let T (N : ℕ):=(Icc 1 (h N)).powersetCard k
  let w (N n : ℕ) (S : Finset ℕ) : ℝ :=
    ((∑ d∈(Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a∈S,(n+a)),
        (μ d : ℝ)*(log (R N / d)) ^ (k+l)) / (Nat.factorial (k+l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ:=(N : ℝ)*(h N : ℝ) ^ k*(log (R N)) ^ (k+2*l) *
    (Nat.choose (2*l) l : ℝ) / ((Nat.factorial k : ℝ)*(Nat.factorial (k+2*l) : ℝ))
  Tendsto (fun N => (∑ S∈T N,∑ n∈Ioc N (2*N),
      (∑ a∈S,if (n+a).Prime then log ((n+a : ℕ) : ℝ) else 0) *
         w N n S) / (C N*log (N : ℝ))) atTop
      (𝓝 ((k : ℝ) / (k+2*l+1)*(2*(2*l+1) / (l+1))*r))
set_option maxHeartbeats 1400000 in
lemma main : H1→H2→H3→MapClusterPt 0 atTop Erdos5.normalizedGap:=by
  classical
  intro mass outside inside
  change MapClusterPt 0 atTop Erdos5.normalizedGap
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro i₀
  let η : ℝ:=min 1 (ε / 8)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η≤1:=min_le_left _ _
  obtain ⟨k,l,r,hk,hl,hr,hr₄,hcoeff⟩:=r4 η hη
  let h (N : ℕ) : ℕ:=⌊η*log (N : ℝ)⌋₊
  let R (N : ℕ) : ℝ:=(N : ℝ) ^ r
  let T (N : ℕ):=(Icc 1 (h N)).powersetCard k
  let w (N n : ℕ) (S : Finset ℕ) : ℝ :=
    ((∑ d∈(Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a∈S,(n+a)),
        (μ d : ℝ)*(log (R N / d)) ^ (k+l)) / (Nat.factorial (k+l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ:=(N : ℝ)*(h N : ℝ) ^ k*(log (R N)) ^ (k+2*l) *
    (Nat.choose (2*l) l : ℝ) / ((Nat.factorial k : ℝ)*(Nat.factorial (k+2*l) : ℝ))
  let θ (n a : ℕ) : ℝ:=if (n+a).Prime then log ((n+a : ℕ) : ℝ) else 0
  let A (N : ℕ) : ℝ:=∑ S∈T N,∑ n∈Ioc N (2*N),w N n S
  let B (N : ℕ) : ℝ:=∑ S∈T N,∑ n∈Ioc N (2*N),
    (∑ a∈Icc 1 (h N) \ S,θ n a)*w N n S
  let D (N : ℕ) : ℝ:=∑ S∈T N,∑ n∈Ioc N (2*N),
    (∑ a∈S,θ n a)*w N n S
  have hA : Tendsto (fun N => A N / C N) atTop (𝓝 1):=mass η r hη hη₁ hr hr₄ k l hk hl
  have hB : Tendsto (fun N => B N / (C N*log (N : ℝ))) atTop (𝓝 η) :=
    outside η r hη hη₁ hr hr₄ k l hk hl
  have hD : Tendsto (fun N => D N / (C N*log (N : ℝ))) atTop
      (𝓝 ((k : ℝ) / (k+2*l+1)*(2*(2*l+1) / (l+1))*r)) :=
    inside η r hη hη₁ hr hr₄ k l hk hl
  have hlim:=(hB.add hD).sub (hA.mul r3)
  rw [mul_one] at hlim
  have hpositive:=hlim.eventually (Ioi_mem_nhds hcoeff)
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let iMin:=max 16 i₀
  obtain ⟨N,hN₂,hNlarge,hNlog,hNpos⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and ((eventually_ge_atTop (iMin.nth Nat.Prime)).and
      ((hlogTop.eventually_ge_atTop (1 / η)).and hpositive))).exists
  have hN₁ : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNlog₀:=Real.log_pos hN₁
  have hH₀ : 0<h N:=by
    have hs : (1 : ℝ)≤η*log (N : ℝ):=by
      have hh:=(div_le_iff₀ hη).1 hNlog
      rwa [mul_comm] at hh
    exact (Nat.le_floor (by simpa only [Nat.cast_one] using hs) : 1 ≤ h N)
  have hHle : (h N : ℝ) ≤ η * log (N : ℝ) := Nat.floor_le (by positivity)
  have hHN : h N≤N:=by
    have hx:=z1 hη₁ hNlog₀.le
    have hy := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by positivity)
    exact_mod_cast (show (h N : ℝ) ≤ N by linarith only [hHle, hx, hy])
  have hR₁ : 1<R N:=Real.one_lt_rpow hN₁ hr
  have hlogR:=Real.log_pos hR₁
  have hchoose : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
  have hC : 0 < C N := by dsimp only [C]; positivity
  have hnorm : 0<C N*log (N : ℝ):=mul_pos hC hNlog₀
  have hNpos' : 0<B N+D N - log (3*(N : ℝ))*A N:=by
    change 0<B N / (C N*log (N : ℝ))+D N / (C N*log (N : ℝ)) -
      A N / C N*(log (3*(N : ℝ)) / log (N : ℝ)) at hNpos
    rw [← add_div,div_mul_div_comm,← sub_div,mul_comm (A N)] at hNpos
    exact (div_pos_iff_of_pos_right hnorm).1 hNpos
  have hparts (S : Finset ℕ) (hS : S∈T N) (n : ℕ) :
      (∑ a∈Icc 1 (h N) \ S,θ n a)+(∑ a∈S,θ n a)
        = ∑ a∈Icc 1 (h N),θ n a :=
    sum_sdiff (mem_powersetCard.1 hS).1
  have hsum : B N+D N - log (3*(N : ℝ))*A N =
      ∑ S∈T N,∑ n∈Ioc N (2*N),
        ((∑ a∈Icc 1 (h N),θ n a) - log (3*(N : ℝ)))*w N n S:=by
    simp only [A,B,D]
    simp_rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← add_mul,← sub_mul]
    refine sum_congr rfl fun S hS => sum_congr rfl fun n _ => ?_
    rw [hparts S hS n]
  rw [hsum] at hNpos'
  obtain ⟨S,hS,hSn⟩:=exists_lt_of_sum_lt (s:=T N) (f:=fun _ => (0 : ℝ))
    (by simpa only [sum_const_zero] using hNpos')
  obtain ⟨n,hn,hnp⟩:=exists_lt_of_sum_lt (s:=Ioc N (2*N)) (f:=fun _ => (0 : ℝ))
    (by simpa only [sum_const_zero] using hSn)
  have hpositive_shift : log (3*(N : ℝ))<∑ a∈Icc 1 (h N),θ n a:=by
    by_contra! hle
    have hnonpos:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle)
      (show 0 ≤ w N n S by dsimp only [w]; positivity)
    have hpos : 0<((∑ a∈Icc 1 (h N),θ n a) - log (3*(N : ℝ)))*w N n S:=by
      simpa using hnp
    exact (not_lt_of_ge hnonpos) hpos
  let P:=(Icc 1 (h N)).filter (fun a => (n+a).Prime)
  have hPcard : 1<P.card:=by
    have hp_sum : ∑ a∈P,log ((n+a : ℕ) : ℝ) =
        ∑ a∈Icc 1 (h N),θ n a:=sum_filter _ _
    have hs : ∑ a∈P,log ((n+a : ℕ) : ℝ)≤(P.card : ℝ)*log (3*(N : ℝ)):=by
      calc
        _≤∑ _∈P,log (3*(N : ℝ)):=by
          apply sum_le_sum
          intro a ha
          have ha':=mem_Icc.1 (mem_filter.1 ha).1
          have hna : n+a≤3*N:=by
            have:=(mem_Ioc.1 hn).2
            omega
          have hna₀ : (0 : ℝ)<((n+a : ℕ) : ℝ):=by
            have:=(mem_Ioc.1 hn).1
            exact_mod_cast (show 0 < n + a by omega)
          apply Real.log_le_log hna₀
          exact_mod_cast hna
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    by_contra! hle
    have hle' : (P.card : ℝ) ≤ 1 := by exact_mod_cast hle
    have hlog₃ : 0 ≤ log (3 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have hh:=z1 hle' hlog₃
    rw [hp_sum] at hs
    linarith only [hs,hh,hpositive_shift]
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.1 hPcard
  wlog hab' : a<b generalizing a b
  · exact this b hb a ha hab.symm (by omega)
  have ha':=mem_Icc.1 (mem_filter.1 ha).1
  have hb':=mem_Icc.1 (mem_filter.1 hb).1
  have hpa:=(mem_filter.1 ha).2
  have hpb:=(mem_filter.1 hb).2
  obtain ⟨i,hi⟩ : ∃ i : ℕ,i.nth Nat.Prime=n+a :=
    Nat.subset_range_nth hpa
  obtain ⟨j,hj⟩ : ∃ j : ℕ,j.nth Nat.Prime=n+b :=
    Nat.subset_range_nth hpb
  have hnth:=Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hiaj : i < j := hnth.lt_iff_lt.1 (by rw [hi, hj]; omega)
  have hnext : (i + 1).nth Nat.Prime ≤ n + b := hj ▸ hnth.monotone (by omega)
  have hiM : iMin<i:=hnth.lt_iff_lt.1 (show iMin.nth Nat.Prime<i.nth Nat.Prime by
    rw [hi]
    have:=(mem_Ioc.1 hn).1
    omega)
  have hi₁ : 16≤i:=(le_max_left 16 i₀).trans hiM.le
  have hi₀ : i₀≤i:=(le_max_right 16 i₀).trans hiM.le
  have hgap : primeGap i≤h N:=by
    unfold primeGap
    omega
  have hNle : N≤i ^ 4:=by
    have hh:=r0 hi₁
    rw [hi] at hh
    have:=(mem_Ioc.1 hn).1
    omega
  have hlogi : 0 < log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hNlogi : log (N : ℝ)≤4*log (i : ℝ):=by
    have hle : (N : ℝ) ≤ (i : ℝ) ^ 4 := by exact_mod_cast hNle
    simpa only [Real.log_pow,Nat.cast_ofNat] using
      Real.log_le_log (show (0 : ℝ) < N by positivity) hle
  have hnormalized : Erdos5.normalizedGap i≤4*η:=by
    apply (div_le_iff₀ hlogi).2
    have hgap' : (primeGap i : ℝ) ≤ h N := by exact_mod_cast hgap
    have hh:=z0 hNlogi hη.le
    linarith only [hgap',hHle,hh]
  refine ⟨i,hi₀,?_⟩
  have hηε : η≤ε / 8:=min_le_right _ _
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (Erdos5.normalizedGap_nonneg i)]
  linarith only [hnormalized,hηε,hε]
end OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def bJ (k n : ℕ) : ℕ:=(ArithmeticFunction.zeta ^ k) n
lemma b1x (k n : ℕ) :
    bJ (k+1) n=∑ d∈n.divisors,bJ k d:=by
  simp only [bJ,pow_succ,ArithmeticFunction.mul_zeta_apply]
lemma b3G (f : ℕ→ℝ) (hf : ∀ n,0≤f n) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,f d) / (q : ℝ)) ≤
      (∑ d∈Finset.Icc 1 Q,f d / (d : ℝ))*(harmonic Q : ℝ):=by
  classical
  let s:=(Finset.Icc 1 Q).sigma fun q => q.divisors
  let t:=(Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ→ℕ × ℕ:=fun x => (x.2,x.1/x.2)
  have he_mem : ∀ x∈s,e x∈t:=by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩:=z9.mp hq
    obtain ⟨hdq,hq0⟩:=Nat.mem_divisors.mp hd
    have hd0 : 0<d:=Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d≤q:=Nat.le_of_dvd hq1 hdq
    have hdivpos : 0<q/d:=Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨z9.mpr ⟨hd0,hdle.trans hqQ⟩,
      z9.mpr ⟨hdivpos,(Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s:=by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩:=Finset.mem_sigma.mp hy
    have hed : d=d':=congrArg Prod.fst he
    have heq : q/d=q'/d':=congrArg Prod.snd he
    have hdq : d ∣ q:=(Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q':=(Nat.mem_divisors.mp hd').1
    have hqq : q=q':=by
      rw [← Nat.div_mul_cancel hdq,← Nat.div_mul_cancel hdq',heq,hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,f d) / (q : ℝ)) =
      ∑ x∈s,f (e x).1 / (e x).1 / (e x).2:=by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply z4 rfl
    intro q hq
    rw [Finset.sum_div]
    apply z4 rfl
    intro d hd
    have hdq:=(Nat.mem_divisors.mp hd).1
    dsimp only [e]
    rw [div_div,← Nat.cast_mul,Nat.mul_div_cancel' hdq]
  rw [hsum]
  calc
    _=∑ x∈s.image e,f x.1 / (x.1 : ℝ) / (x.2 : ℝ):=by
      rw [Finset.sum_image he_inj]
    _≤∑ x∈t,f x.1 / (x.1 : ℝ) / (x.2 : ℝ) :=
      z2 (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (z6 _)) (z6 _))
    _=_:=by
      simp only [t,Finset.sum_product,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,
        harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      rw [Finset.sum_comm]
lemma b1e (k Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(bJ k q : ℝ) / (q : ℝ)) ≤
      (harmonic Q : ℝ) ^ k:=by
  induction k with
  | zero =>
    by_cases hQ : Q=0
    · subst Q;simp
    · have hQ1 : 1≤Q:=Nat.one_le_iff_ne_zero.mpr hQ
      simp [bJ,ArithmeticFunction.one_apply,ite_div,hQ1]
  | succ k ih =>
    have h:=b3G (fun n => (bJ k n : ℝ))
      (fun n => z6 _) Q
    simp only [b1x,Nat.cast_sum] at ⊢
    apply h.trans
    rw [pow_succ]
    exact z1 ih (by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      exact zf fun _ _ => inv_nonneg.mpr (z6 _))
noncomputable def residueSlice (f : ℕ→ℝ) (L U q c : ℕ) : ℝ :=
  ∑ n∈(Finset.Ioc L U).filter (fun n => n % q=c),f n
noncomputable def residuePrefix (f : ℕ→ℝ) (Y q c : ℕ) : ℝ :=
  residueSlice f 0 Y q c
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def endpointError (x : ℝ) (q : ℕ) : NNReal :=
  (Finset.range q).sup fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c - x/q.totient|)
      (abs_nonneg _) else 0
lemma b4A (X : ℕ) {q c : ℕ} (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt X q c - (X:ℝ)/q.totient| ≤
      (endpointError X q : ℝ):=by
  have h:=Finset.le_sup (f:=fun c => if Nat.Coprime c q then
    NNReal.mk (|residuePrefix ArithmeticFunction.vonMangoldt ⌊(X:ℝ)⌋₊ q c -
      (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (zc.mpr hc)
  have hr:=NNReal.coe_le_coe.mpr h
  simpa only [if_pos hcop,NNReal.coe_mk,Nat.floor_natCast,endpointError] using hr
def BombieriVinogradov : Prop :=
  ∀ A : ℝ,0<A→∃ b : ℝ,0<b∧∃ M : ℝ,0<M∧∃ x₀ : ℝ,1<x₀ ∧
    ∀ x : ℝ,x₀≤x →
      (∑ q∈Finset.Icc 1 ⌊x^(1/2:ℝ)*(Real.log x)^(-b)⌋₊,
        (endpointError x q : ℝ))≤M*x*(Real.log x)^(-A)
lemma b2f {Q X : ℕ} (hQX : Q≤X) (hL : 1≤Real.log (X:ℝ)) :
    (harmonic Q : ℝ)≤2*Real.log (X:ℝ):=by
  have hmono : (harmonic Q : ℝ)≤(harmonic X : ℝ):=by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact z2 (Finset.range_mono hQX) (by intros; positivity)
  have hh:=harmonic_le_one_add_log X
  linarith
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
noncomputable def bt (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊,χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def b5 (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  bt x χ-if χ=1 then (x:ℂ) else 0
lemma b2k (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q,χ (c:ZMod q)⁻¹*bt x χ=
      (q.totient:ℂ)*(residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c:ℂ):=by
  classical
  have : NeZero q:=⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q):=(ZMod.isUnit_iff_coprime c q).mpr hcop
  have he (n : ℕ) : (c:ZMod q)=(n:ZMod q) ↔ n%q=c:=by
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
    exact eq_comm
  unfold bt
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
  simp only [residuePrefix,residueSlice,Complex.ofReal_sum,Finset.sum_filter,Finset.mul_sum]
  apply z4 rfl
  intro n _
  split_ifs <;> simp
lemma b2y (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    ∑ χ : DirichletCharacter ℂ q,χ (c:ZMod q)⁻¹*b5 x χ=
      (q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
  classical
  have : NeZero q:=⟨ne_of_gt hq⟩
  have hu : IsUnit (c:ZMod q):=(ZMod.isUnit_iff_coprime c q).mpr hcop
  have huinv : IsUnit (c:ZMod q)⁻¹:=by
    obtain ⟨u,hu⟩:=hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have ht : (q.totient:ℂ)≠0 := by exact_mod_cast ne_of_gt (Nat.totient_pos.mpr hq)
  simp only [b5,mul_sub,Finset.sum_sub_distrib]
  rw [b2k x hq hc hcop]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,MulChar.one_apply huinv,one_mul]
  push_cast
  field_simp
lemma b1y (x : ℝ) {q c : ℕ} (hq : 0<q)
    (hc : c<q) (hcop : Nat.Coprime c q) :
    |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤
      (∑ χ : DirichletCharacter ℂ q,‖b5 x χ‖)/(q.totient:ℝ):=by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (le_div_iff₀ hphi).mpr
  have hh:=b2y x hq hc hcop
  calc
    _=‖(q.totient:ℂ)*((residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _=‖∑ χ : DirichletCharacter ℂ q,χ (c:ZMod q)⁻¹*b5 x χ‖:=congrArg norm hh.symm
    _≤∑ χ : DirichletCharacter ℂ q,‖χ (c:ZMod q)⁻¹*b5 x χ‖:=norm_sum_le _ _
    _≤_:=by
      apply z5
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
noncomputable def b08 (x : ℝ) (q : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q,‖b5 x χ‖)/(q.totient:ℝ)
lemma b3H (x : ℝ) (q : ℕ) : 0≤b08 x q:=by
  unfold b08
  positivity
lemma b1z (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤b08 x q:=by
  change (endpointError x q:ℝ)≤(⟨b08 x q,b3H x q⟩:NNReal)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro c hc
  split_ifs with hcop
  · exact NNReal.coe_le_coe.mp (b1y x hq (zc.mp hc) hcop)
  · exact bot_le
lemma b2z (X : ℕ) {q : ℕ} (hq : 0<q) :
    (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)≤(Nat.log 2 X:ℝ)*Real.log q:=by
  classical
  let S:=(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q∧ArithmeticFunction.vonMangoldt n≠0)
  have he : (∑ n∈(Finset.Ioc 0 X).filter (fun n => ¬Nat.Coprime n q),
      ArithmeticFunction.vonMangoldt n)=∑ n∈S,ArithmeticFunction.vonMangoldt n:=by
    simp only [S,Finset.sum_filter]
    apply z4 rfl
    intro n _
    by_cases hcop : Nat.Coprime n q <;> by_cases hn : ArithmeticFunction.vonMangoldt n=0 <;> simp [hcop,hn]
  rw [he]
  have hsub : S⊆(q^(Nat.log 2 X)).divisors:=by
    intro n hn
    obtain ⟨hnI,hnq,hnv⟩:=z8.mp hn
    obtain ⟨p,k,hp,_hk,hpkn⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
    have hp' : p.Prime:=Nat.prime_iff.mpr hp
    have hdp : p∣q:=by
      by_contra hd
      have hc:=(hp'.coprime_iff_not_dvd).mpr hd
      exact hnq (hpkn ▸ hc.pow_left k)
    have hkX : k≤Nat.log 2 X:=by
      apply Nat.le_log_of_pow_le (by norm_num : 1<2)
      calc
        2^k≤p^k:=Nat.pow_le_pow_left hp'.two_le k
        _=n:=hpkn
        _≤X:=(zb.mp hnI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
    rw [←hpkn]
    exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
  calc
    _≤∑ n∈(q^(Nat.log 2 X)).divisors,ArithmeticFunction.vonMangoldt n :=
      z2 hsub (fun _ _ _ => z7)
    _=Real.log ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
    _ = _ := by rw [Nat.cast_pow,Real.log_pow]
lemma b2A {q : ℕ} (hq : 0<q) (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1:=by
  have : NeZero q:=⟨ne_of_gt hq⟩
  constructor
  · intro h
    rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
  · rintro rfl
    exact DirichletCharacter.primitiveCharacter_one
lemma b0J (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖bt x χ-bt x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=by
  have hsame (n : ℕ) (hn : Nat.Coprime n q) :
      χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
    simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
  have hzero (n : ℕ) (hn : ¬Nat.Coprime n q) : χ (n:ZMod q)=0 :=
    χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
  calc
    _=‖∑ n∈Finset.Ioc 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖:=by
      congr 1
      simp only [bt,sub_mul,Finset.sum_sub_distrib]
    _≤∑ n∈Finset.Ioc 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
        (ArithmeticFunction.vonMangoldt n:ℂ)‖:=norm_sum_le _ _
    _≤∑ n∈(Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),ArithmeticFunction.vonMangoldt n:=by
      rw [Finset.sum_filter]
      apply z5
      intro n _
      by_cases hn : Nat.Coprime n q
      · simp [hn,hsame n hn]
      · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg z7]
        exact mul_le_of_le_one_left z7
          (χ.primitiveCharacter.norm_le_one _)
    _≤_:=b2z _ hq
lemma b0Q (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖b5 x χ-b5 x χ.primitiveCharacter‖≤
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=by
  have he : b5 x χ-b5 x χ.primitiveCharacter=
      bt x χ-bt x χ.primitiveCharacter:=by
    simp only [b5,b2A hq χ]
    ring
  rw [he]
  exact b0J x hq χ
lemma b1U (x : ℝ) {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) :
    ‖b5 x χ‖≤‖b5 x χ.primitiveCharacter‖+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=by
  have hn:=norm_add_le (b5 x χ.primitiveCharacter)
    (b5 x χ-b5 x χ.primitiveCharacter)
  rw [add_sub_cancel] at hn
  exact hn.trans (add_le_add_right (b0Q x hq χ) _)
lemma b13 (x : ℝ) {q : ℕ} (hq : 0<q) :
    b08 x q≤
      (∑ χ : DirichletCharacter ℂ q,‖b5 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=by
  have : NeZero q:=⟨ne_of_gt hq⟩
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcard : Fintype.card (DirichletCharacter ℂ q)=q.totient:=by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  unfold b08
  calc
    _≤(∑ χ : DirichletCharacter ℂ q,(‖b5 x χ.primitiveCharacter‖+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q))/(q.totient:ℝ) :=
      zd (z5 (fun χ _ => b1U x hq χ)) hphi.le
    _=_:=by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,add_div]
      congr 1
      exact mul_div_cancel_left₀ _ hphi.ne'
noncomputable def bd (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖b5 x χ‖
lemma b1k (x : ℝ) (d : ℕ) : 0≤bd x d:=by
  unfold bd
  positivity
lemma b41 (x : ℝ) {q : ℕ} (hq : 0<q) :
    (∑ χ : DirichletCharacter ℂ q,‖b5 x χ.primitiveCharacter‖)≤
      ∑ d∈q.divisors,bd x d:=by
  classical
  let i : DirichletCharacter ℂ q→Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ)→DirichletCharacter ℂ q :=
    fun p => if h : p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ)=χ:=by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i:=by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S:=q.divisors.sigma (fun d =>
    (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive)
  have hsub : Finset.univ.image i⊆S:=by
    intro p hp
    obtain ⟨χ,_,rfl⟩:=Finset.mem_image.mp hp
    exact Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
      z8.mpr ⟨Finset.mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _=∑ p∈Finset.univ.image i,‖b5 x p.2‖:=by
      rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
    _≤∑ p∈S,‖b5 x p.2‖ :=
      z2 hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [Finset.sum_sigma]; rfl
lemma b1f (x : ℝ) {q : ℕ} (hq : 0<q) :
    (endpointError x q:ℝ)≤(∑ d∈q.divisors,bd x d)/(q.totient:ℝ)+
      (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=by
  apply (b1z x hq).trans
  apply (b13 x hq).trans
  exact add_le_add_left (zd (b41 x hq) (z6 _)) _
lemma b1V (q : ℕ) : q≤q.divisors.card*q.totient:=by
  calc
    q=∑ d∈q.divisors,d.totient:=(Nat.sum_totient q).symm
    _≤∑ _d∈q.divisors,q.totient:=by
      apply z5
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2))
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
lemma b4d (q : ℕ) : bJ 2 q=q.divisors.card:=by
  rw [show 2=1+1 from rfl,b1x]
  calc
    _=∑ _d∈q.divisors,1:=by
      apply z4 rfl
      intro d hd
      simp [bJ,ArithmeticFunction.zeta_apply_ne
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)).ne']
    _ = _ := by simp
lemma b1l (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
  apply le_trans (z5 (g:=fun q => (bJ 2 q:ℝ)/(q:ℝ)) ?_)
    (b1e 2 Q)
  intro q hq
  have hq0 : (0:ℝ)<q := by exact_mod_cast (z9.mp hq).1
  have hp : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (z9.mp hq).1
  rw [b4d,div_le_div_iff₀ hp hq0,one_mul]
  exact_mod_cast b1V q
lemma b1Q (f : ℕ→ℝ) (hf : ∀ n,0≤f n) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,f d) / (q.totient : ℝ)) ≤
      (∑ d∈Finset.Icc 1 Q,f d / (d.totient : ℝ))*(harmonic Q : ℝ)^2:=by
  classical
  let s:=(Finset.Icc 1 Q).sigma fun q => q.divisors
  let t:=(Finset.Icc 1 Q) ×ˢ (Finset.Icc 1 Q)
  let e : (a : ℕ) × ℕ→ℕ × ℕ:=fun x => (x.2,x.1/x.2)
  have he_mem : ∀ x∈s,e x∈t:=by
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩:=z9.mp hq
    obtain ⟨hdq,hq0⟩:=Nat.mem_divisors.mp hd
    have hd0 : 0<d:=Nat.pos_of_dvd_of_pos hdq hq1
    have hdle : d≤q:=Nat.le_of_dvd hq1 hdq
    have hdivpos : 0<q/d:=Nat.div_pos hdle hd0
    exact Finset.mem_product.mpr ⟨z9.mpr ⟨hd0,hdle.trans hqQ⟩,
      z9.mpr ⟨hdivpos,(Nat.div_le_self q d).trans hqQ⟩⟩
  have he_inj : Set.InjOn e s:=by
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hq',hd'⟩:=Finset.mem_sigma.mp hy
    have hed : d=d':=congrArg Prod.fst he
    have heq : q/d=q'/d':=congrArg Prod.snd he
    have hdq : d ∣ q:=(Nat.mem_divisors.mp hd).1
    have hdq' : d' ∣ q':=(Nat.mem_divisors.mp hd').1
    have hqq : q=q':=by
      rw [← Nat.div_mul_cancel hdq,← Nat.div_mul_cancel hdq',heq,hed]
    subst d'
    subst q'
    rfl
  have hsum : (∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,f d) / (q.totient : ℝ)) ≤
      ∑ x∈s,f (e x).1 / (e x).1.totient / (e x).2.totient:=by
    dsimp only [s]
    rw [Finset.sum_sigma]
    apply z5
    intro q hq
    rw [Finset.sum_div]
    apply z5
    intro d hd
    have hdq:=(Nat.mem_divisors.mp hd).1
    have hq0 : 0<q:=(z9.mp hq).1
    have hd0 : 0<d:=Nat.pos_of_dvd_of_pos hdq hq0
    have hk0 : 0<q/d:=Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd0
    have ht : (d.totient:ℝ)*(q/d).totient≤q.totient:=by
      have hh:=Nat.totient_super_multiplicative d (q/d)
      rw [Nat.mul_div_cancel' hdq] at hh
      exact_mod_cast hh
    dsimp only [e]
    rw [div_div]
    exact ze (hf d) (mul_pos
      (by exact_mod_cast Nat.totient_pos.mpr hd0) (by exact_mod_cast Nat.totient_pos.mpr hk0)) ht
  apply hsum.trans
  calc
    _=∑ x∈s.image e,f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ):=by
      rw [Finset.sum_image he_inj]
    _≤∑ x∈t,f x.1 / (x.1.totient : ℝ) / (x.2.totient : ℝ) :=
      z2 (Finset.image_subset_iff.mpr he_mem)
        (fun x _ _ => div_nonneg (div_nonneg (hf _) (z6 _)) (z6 _))
    _=(∑ d∈Finset.Icc 1 Q,f d/(d.totient:ℝ))*(∑ k∈Finset.Icc 1 Q,(1:ℝ)/k.totient):=by
      simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    _≤_:=z0 (b1l Q)
      (zf (fun _ _ => div_nonneg (hf _) (z6 _)))
lemma b0R (x : ℝ) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ))≤
      (∑ d∈Finset.Icc 1 Q,bd x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
      (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log Q:=by
  calc
    _≤∑ q∈Finset.Icc 1 Q,((∑ d∈q.divisors,bd x d)/(q.totient:ℝ)+
        (Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q) :=
      z5 (fun q hq => b1f x (z9.mp hq).1)
    _=(∑ q∈Finset.Icc 1 Q,(∑ d∈q.divisors,bd x d)/(q.totient:ℝ))+
        ∑ q∈Finset.Icc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log q:=Finset.sum_add_distrib
    _≤_:=by
      apply add_le_add (b1Q _ (b1k x) Q)
      calc
        _≤∑ _q∈Finset.Icc 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Real.log Q:=by
          apply z5
          intro q hq
          exact z0 (Real.log_le_log
            (by exact_mod_cast (z9.mp hq).1) (by exact_mod_cast (z9.mp hq).2))
            (z6 _)
        _ = _ := by simp [mul_assoc]
noncomputable def b1 (T : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] theorem arithmeticCutoff_apply (T n : ℕ) (f : ArithmeticFunction ℝ) :
    b1 T f n=if n≤T then f n else 0:=rfl
lemma b5j (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      b1 U ArithmeticFunction.vonMangoldt+
      b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
      b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
        b1 U ArithmeticFunction.vonMangoldt*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)+
      ((ArithmeticFunction.moebius:ArithmeticFunction ℝ)-b1 V ArithmeticFunction.moebius)*
        (ArithmeticFunction.vonMangoldt-b1 U ArithmeticFunction.vonMangoldt)*
        (ArithmeticFunction.zeta:ArithmeticFunction ℝ):=by
  rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
  have hmu : (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*ArithmeticFunction.zeta=1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  linear_combination
    (b1 U ArithmeticFunction.vonMangoldt-ArithmeticFunction.vonMangoldt)*hmu
noncomputable def b4 (U : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.vonMangoldt-b1 U ArithmeticFunction.vonMangoldt)*
    (ArithmeticFunction.zeta:ArithmeticFunction ℝ)
lemma b0l (U n : ℕ) :
    b4 U n=
      ∑ d∈n.divisors,if U<d then ArithmeticFunction.vonMangoldt d else 0:=by
  rw [b4,ArithmeticFunction.coe_mul_zeta_apply]
  apply z4 rfl
  intro d _
  change ArithmeticFunction.vonMangoldt d-(if d≤U then ArithmeticFunction.vonMangoldt d else 0)=_
  by_cases hd : d≤U
  · simp [hd,not_lt_of_ge hd]
  · simp [hd,lt_of_not_ge hd]
lemma b2b (U n : ℕ) :
    0≤b4 U n:=by
  rw [b0l]
  exact zf (fun _ _ => by split_ifs <;> positivity)
lemma b2c (U n : ℕ) :
    b4 U n≤Real.log n:=by
  rw [b0l,←ArithmeticFunction.vonMangoldt_sum]
  apply z5
  intro d _
  split_ifs
  · rfl
  · exact z7
lemma b1A {U n : ℕ} (hn : n≤U) :
    b4 U n=0:=by
  rw [b0l]
  apply Finset.sum_eq_zero
  intro d hd
  have hdle:=Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1
  exact if_neg (by omega)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b2B {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j):=by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
    apply z5
    intro i hi
    apply z5
    intro j hj
    have h:=mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):=by
    rw [Finset.sum_comm]
    apply z4 rfl
    intro i hi
    apply z4 rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _≤_:=hh
    _=_:=by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hswap]
      simp only [Finset.mul_sum]
      ring
lemma b1B {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):=by
  calc
    _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
      apply z4 rfl
      intro i _
      apply z4 rfl
      intro j _
      change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
      congr 1
      ring
    _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
      apply z5
      intro i _
      apply z5
      intro j _
      simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
        Complex.re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _≤_:=b2B s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma b5k {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:=by
  let c : ι→ℂ:=fun i => inner ℂ (v i) x
  let y : E:=∑ i∈s,c i • v i
  let A : ℝ:=∑ i∈s,‖c i‖^2
  have hA : 0≤A:=zf (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A:=by
    apply (b1B s v c).trans
    calc
      _≤∑ i∈s,‖c i‖^2*B:=z5
        (fun i hi => z0 (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←Finset.sum_mul,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ):=by
    simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
    apply z4 rfl
    intro i _
    change inner ℂ (v i) x*inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
  have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2:=by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod:=z0 hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _≤_:=hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bT (x : ℝ) : ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bT 0=1 := by simp [bT]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bT x‖=1 := by simp [bT,Complex.norm_exp]
lemma b5y (x y : ℝ) : bT (x+y)=bT x*bT y:=by
  unfold bT
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
lemma b5r (x : ℝ) : conj (bT x)=bT (-x):=by
  unfold bT
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring
lemma b5b (n : ℕ) (x : ℝ) : bT ((n:ℝ)*x)=bT x^n:=by
  unfold bT
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
lemma b51 {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bT x-1‖:=by
  rw [bT,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2:=by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h:=Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0:=ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
lemma b4B (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈Finset.range N,bT ((n:ℝ)*x)‖≤1/(2*|x|):=by
  have ha : 0<|x|:=abs_pos.mpr hx0
  have hden:=b51 hx
  have hn : 0<‖bT x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he:=geom_sum_mul (bT x) N
  have hnorm:=congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bT x^N-1‖≤2:=by
    calc
      _≤‖bT x^N‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈Finset.range N,bT x^n‖*(4*|x|)≤2:=by
    exact (z0 hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [b5b]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
lemma b3n {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i∧t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(harmonic D:ℝ):=by
  classical
  let r : ι→ℕ:=fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈Finset.Icc 1 D:=by
    intro i hi
    exact z9.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : Set.InjOn r s:=by
    intro i hi j hj he
    by_contra hij
    have h:=hsep i hi j hj hij
    have hil := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu:=Nat.lt_floor_add_one (t i)
    have hju:=Nat.lt_floor_add_one (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _≤∑ i∈s,1/(r i:ℝ):=by
      apply z5
      intro i hi
      apply one_div_le_one_div_of_le
      · exact_mod_cast (z9.mp (hr i hi)).1
      · exact Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    _=∑ k∈s.image r,1/(k:ℝ):=(Finset.sum_image (f:=fun k : ℕ => (1:ℝ)/k) hinj).symm
    _≤∑ k∈Finset.Icc 1 D,1/(k:ℝ) :=
      z2 (Finset.image_subset_iff.mpr hr)
        (fun _ _ _ => by positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]
lemma b1R {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i∧t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh:=b3n s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := z0 (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h:=(div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm:=z0 hh hDr.le
  rw [Finset.mul_sum] at hm
  calc
    _=∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
      apply z4 rfl
      intro i _
      field_simp
    _≤_:=hm
@[simp] theorem bvExp_int (m : ℤ) : bT m=1:=by
  unfold bT
  have he : Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma b5v (x : ℝ) (m : ℤ) : bT (x-m)=bT x:=by
  rw [sub_eq_add_neg,b5y]
  have h : bT (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def b17 (x : ℝ) : ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma b3Y (x : ℝ) : |b17 x|≤1/2:=by
  have hl:=Int.floor_le (x+1/2)
  have hu:=Int.lt_floor_add_one (x+1/2)
  dsimp [b17]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma b5s (x : ℝ) : bT (b17 x)=bT x:=b5v _ _
lemma b42 (N : ℕ) (x : ℝ) :
    (∑ n∈Finset.range N,bT ((n:ℝ)*b17 x))=
      ∑ n∈Finset.range N,bT ((n:ℝ)*x):=by
  simp_rw [b5b,b5s]
lemma b2C {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|b17 (θ i-a)-b17 (θ j-a)|:=by
  have h:=hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [b17]
  convert h using 2
  push_cast
  ring
lemma b0K {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈Finset.range N,bT ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
  classical
  let t:=s.erase i
  let r:=fun j => b17 (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j|:=by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0:=by
    intro j hj hj0
    have h:=hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:=by
    intro j hj k hk hjk
    exact b2C s θ hsep (θ i)
      (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
    intro b
    apply b1R _ _ hD
    · intro j hj
      exact ⟨hr j ((z8.mp hj).1),(b3Y _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h:=hpair j ((z8.mp hj).1) k ((z8.mp hk).1) hjk
      have hjb:=(z8.mp hj).2
      have hkb:=(z8.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
    have hp:=hhalf true
    have hm:=hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he:=Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈Finset.range N,bT ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ):=by
    calc
      _≤∑ j∈t,1/(2*|r j|):=by
        apply z5
        intro j hj
        rw [←b42]
        exact b4B N (b3Y _) (hn j hj)
      _=(∑ j∈t,1/|r j|)/2:=by
        rw [Finset.sum_div]
        apply z4 rfl
        intro j _
        ring
      _ ≤ _ := by linarith
  rw [←Finset.sum_erase_add _ _ hi]
  have hd : ‖∑ n∈Finset.range N,bT ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd]
  linarith
noncomputable def bS (N : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n => bT (-((n:ℕ):ℝ)*θ))
lemma b3I (N : ℕ) (θ η : ℝ) :
    inner ℂ (bS N θ) (bS N η)=
      ∑ n∈Finset.range N,bT ((n:ℝ)*(θ-η)):=by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bS]
  simp_rw [mul_comm (bT _)]
  simp_rw [b5r,←b5y]
  have he : ∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
    intro n
    ring
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => bT ((n:ℝ)*(θ-η))) N
lemma b18 (N : ℕ) (θ : ℝ) (a : Fin N→ℂ) :
    inner ℂ (bS N θ) (WithLp.toLp 2 a)=
      ∑ n:Fin N,a n*bT (((n:ℕ):ℝ)*θ):=by
  simp only [PiLp.inner_apply,RCLike.inner_apply,bS]
  apply z4 rfl
  intro n _
  rw [b5r]
  congr 2
  ring
lemma b4R {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) (a : Fin N→ℂ) :
    (∑ i∈s,‖∑ n:Fin N,a n*bT (((n:ℕ):ℝ)*θ i)‖^2)≤
      ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
  have hH : 0≤(harmonic D:ℝ):=by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact zf (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
  have hB : 0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ) := by positivity
  have hr : ∀ i∈s,(∑ j∈s,‖inner ℂ (bS N (θ i))
      (bS N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
    intro i hi
    simp_rw [b3I]
    have hh:=b0K s (fun i => -θ i) hD
      (fun j hj k hk hjk m => by
        have h:=hsep j hj k hk hjk (-m)
        have he : -θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
          push_cast
          ring
        rw [he,abs_neg]
        exact h) N hi
    convert hh using 1
    apply z4 rfl
    intro j _
    congr 1
    apply z4 rfl
    intro n _
    congr 1
    ring
  have h:=b5k s (fun i => bS N (θ i)) hB hr (WithLp.toLp 2 a)
  simpa only [b18,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma b5w (r : ℚ) (hr : r≠0) : 1/(r.den:ℝ)≤|(r:ℝ)|:=by
  have hn : r.num≠0:=fun h => hr (Rat.zero_of_num_zero h)
  have ha : (1:ℝ)≤|(r.num:ℝ)|:=by
    exact_mod_cast Int.one_le_abs hn
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos : (0:ℝ)<r.den)]
  exact zd ha (z6 _)
lemma b2D {r t : ℚ} {Q : ℕ}
    (hr : 0≤r∧r<1) (ht : 0≤t∧t<1) (hrt : r≠t)
    (hrQ : r.den≤Q) (htQ : t.den≤Q) (m : ℤ) :
    1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
  have hu0 : r-t-(m:ℚ)≠0:=by
    intro he
    have hm0 : m=0:=by
      have hlo : (-1:ℚ)<(m:ℚ) := by linarith [hr.1,ht.2]
      have hup : (m:ℚ)<1 := by linarith [ht.1,hr.2]
      have h1 : (-1:ℤ) < m := by exact_mod_cast hlo
      have h2 : m<1 := by exact_mod_cast hup
      omega
    simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
    exact hrt he
  have hd : (r-t-(m:ℚ)).den≤Q^2:=by
    rw [Rat.sub_intCast_den]
    calc
      _≤r.den*t.den:=Nat.le_of_dvd (Nat.mul_pos r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
      _≤Q*Q:=Nat.mul_le_mul hrQ htQ
      _ = _ := by ring
  have hl:=b5w (r-t-(m:ℚ)) hu0
  push_cast at hl
  exact (one_div_le_one_div_of_le
    (by exact_mod_cast (r-t-(m:ℚ)).den_pos : (0:ℝ)<(r-t-(m:ℚ)).den)
    (by exact_mod_cast hd)).trans hl
lemma b2E (s : Finset ℚ) {Q : ℕ} (hQ : 0<Q)
    (hs : ∀ r∈s,0≤r∧r<1∧r.den≤Q) (N : ℕ) (a : Fin N→ℂ) :
    (∑ r∈s,‖∑ n:Fin N,a n*bT (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
  have h:=b4R s (fun r => (r:ℝ)) (pow_pos hQ 2)
    (fun r hr t ht hrt m => b2D
      ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
      (hs r hr).2.2 (hs t ht).2.2 m) N a
  simpa only [Nat.cast_pow] using h
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b5p {q : ℕ} [NeZero q] (a : ZMod q) :
    conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma b2Z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹ : DirichletCharacter ℂ q) 1:=by
  simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
  apply z4 rfl
  intro a _
  rw [b5p]
  have h : conj (χ a)=(χ⁻¹) a:=MulChar.star_apply' χ a
  rw [h,mul_comm]
lemma b2F {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
  have hf : ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hh:=congrFun (ZMod.dft_dft χ) (-1)
  rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
  change ZMod.dft (χ⁻¹ : DirichletCharacter ℂ q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
  simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
  rw [b2Z,mul_comm]
  exact hh
lemma b1M {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
  have h:=b2F hχ
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
noncomputable def bZ {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    EuclideanSpace ℂ (DirichletCharacter ℂ q):=WithLp.toLp 2 (fun χ => χ u)
lemma b52 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    conj (χ u)=χ (u.val⁻¹):=by
  change star (χ (u:ZMod q))=_
  rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma b3J {q : ℕ} [NeZero q] (u v : (ZMod q)ˣ) :
    inner ℂ (bZ u) (bZ v)=if u=v then (q.totient:ℂ) else 0:=by
  classical
  simp only [PiLp.inner_apply,RCLike.inner_apply,bZ]
  simp_rw [b52]
  have he : (∑ χ : DirichletCharacter ℂ q,χ v*χ (u.val⁻¹))=
      ∑ χ : DirichletCharacter ℂ q,χ (u.val⁻¹)*χ v:=by
    apply z4 rfl
    intro χ _
    rw [mul_comm]
  rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
  simp only [Units.val_inj]
lemma b3K {q : ℕ} [NeZero q] (f : (ZMod q)ˣ→ℂ) :
    (∑ χ : DirichletCharacter ℂ q,‖∑ u : (ZMod q)ˣ,f u*χ u‖^2)≤
      (q.totient:ℝ)*(∑ u : (ZMod q)ˣ,‖f u‖^2):=by
  classical
  have hv : ∀ u : (ZMod q)ˣ,(∑ v : (ZMod q)ˣ,
      ‖inner ℂ (bZ u) (bZ v)‖)=(q.totient:ℝ):=by
    intro u
    simp only [b3J]
    simp_rw [apply_ite norm]
    simp
  have h:=b1B Finset.univ (fun u : (ZMod q)ˣ => bZ u) f
  simp_rw [hv] at h
  rw [←Finset.sum_mul,mul_comm] at h
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,bZ,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] using h
noncomputable def ba {q N : ℕ} (a : Fin N→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
noncomputable def bm {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : ZMod q) : ℂ :=
  ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma b1W {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (χ⁻¹).IsPrimitive:=by
  change (χ⁻¹).conductor=q
  rw [DirichletCharacter.conductor_inv]
  exact hχ
lemma b5d {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : ZMod q→ℂ) :
    (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro x hx
    have hu : ¬IsUnit x:=by
      rintro ⟨u,rfl⟩
      exact hx ⟨u,rfl⟩
    rw [MulChar.map_nonunit _ hu,zero_mul]
  · intro u
    rfl
lemma b0n {q N : ℕ} [NeZero q]
    (a : Fin N→ℂ) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    gaussSum (χ⁻¹) ZMod.stdAddChar*ba a χ=
      ∑ u:(ZMod q)ˣ,bm (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
  have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
    (b1W hχ) (((n:ℕ):ZMod q))
  simp only [inv_inv] at hg
  unfold ba
  rw [Finset.mul_sum]
  calc
    _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
      apply z4 rfl
      intro n _
      rw [hg]
      ring
    _=∑ x:ZMod q,(χ⁻¹) x*bm a x:=by
      simp only [gaussSum,AddChar.mulShift_apply,Finset.mul_sum,bm]
      rw [Finset.sum_comm]
      apply z4 rfl
      intro x _
      apply z4 rfl
      intro n _
      ring
    _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*bm (q:=q) a (u:ZMod q):=b5d _ _
    _=_:=by
      apply z4 rfl
      intro u _
      rw [mul_comm]
lemma b2G {q N : ℕ} [NeZero q] (a : Fin N→ℂ) :
    (q:ℝ)/(q.totient:ℝ)*
        (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖ba a χ‖^2)≤
      ∑ u:(ZMod q)ˣ,‖bm (q:=q) a (u:ZMod q)‖^2:=by
  classical
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hs : (q:ℝ)*
        (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖ba a χ‖^2)≤
      (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖bm (q:=q) a (u:ZMod q)‖^2):=by
    rw [Finset.mul_sum]
    calc
      _=∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
          ‖∑ u:(ZMod q)ˣ,bm (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
        apply z4 rfl
        intro χ hχ
        have hp:=(z8.mp hχ).2
        have h:=congrArg (fun z:ℂ => ‖z‖^2) (b0n a hp)
        rwa [norm_mul,mul_pow,b1M (b1W hp)] at h
      _≤∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,bm (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
        z2 (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _=∑ χ:DirichletCharacter ℂ q,‖∑ u:(ZMod q)ˣ,bm (q:=q) a (u:ZMod q)*χ u‖^2:=by
        exact Fintype.sum_bijective (fun χ : DirichletCharacter ℂ q => χ⁻¹)
          inv_involutive.bijective _ _ (fun _ => rfl)
      _≤_:=b3K _
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
noncomputable def b0o {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : ℚ:=(u.val.val:ℚ)/q
lemma b3Z {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) : (b0o u).den=q:=by
  have hc : Nat.Coprime u.val.val q:=(ZMod.isUnit_iff_coprime _ _).mp
    (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
  have he : b0o u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
    rw [Rat.divInt_eq_div]
    simp only [b0o,Int.cast_natCast]
  rw [he,Rat.den_divInt]
  simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
    Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma b2H {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    0≤b0o u∧b0o u<1:=by
  have hq : (0:ℚ)<q := by exact_mod_cast NeZero.pos q
  exact ⟨div_nonneg (z6 _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
noncomputable def b1X {Q : ℕ} (x : Σ q:Fin Q,(ZMod (q.val+1))ˣ) : ℚ:=b0o x.2
lemma b43 (Q : ℕ) :
    Function.Injective (b1X (Q:=Q)):=by
  rintro ⟨q,u⟩ ⟨r,v⟩ he
  have hd:=congrArg Rat.den he
  simp only [b1X,b3Z] at hd
  have hqr : q=r := Fin.ext (by omega)
  subst r
  have hv : u=v:=by
    apply Units.val_injective
    apply ZMod.val_injective
    change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
    have hq : ((q.val+1:ℕ):ℚ)≠0 := by positivity
    have he':=(div_left_inj' hq).mp he
    exact_mod_cast he'
  subst v
  rfl
lemma b3o {q N : ℕ} [NeZero q] (a : Fin N→ℂ) (u : (ZMod q)ˣ) :
    bm (q:=q) a (u:ZMod q)=
      ∑ n:Fin N,a n*bT (((n:ℕ):ℝ)*(b0o u:ℝ)):=by
  unfold bm
  apply z4 rfl
  intro n _
  congr 1
  have he : (((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q) := by simp
  rw [←he]
  have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bT b0o
  push_cast
  congr 1
  ring
lemma b0p (Q N : ℕ) (a : Fin N→ℂ) :
    (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
      (∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ => χ.IsPrimitive),
        ‖ba a χ‖^2))≤
      ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
  classical
  by_cases hQ : Q=0
  · subst Q
    simp only [Finset.univ_eq_empty,Finset.sum_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),
      zero_mul,add_zero]
    positivity
  have hQpos : 0<Q:=Nat.pos_of_ne_zero hQ
  let s : Finset ℚ:=Finset.univ.image (b1X (Q:=Q))
  have hs : ∀ r∈s,0≤r∧r<1∧r.den≤Q:=by
    intro r hr
    obtain ⟨⟨q,u⟩,_,rfl⟩:=Finset.mem_image.mp hr
    exact ⟨(b2H u).1,(b2H u).2,by
      rw [b1X,b3Z]
      omega⟩
  calc
    _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖bm (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
      z5 (fun _ _ => b2G a)
    _=∑ r∈s,‖∑ n:Fin N,a n*bT (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
      dsimp only [s]
      rw [Finset.sum_image (b43 Q).injOn,Fintype.sum_sigma]
      apply z4 rfl
      intro q _
      apply z4 rfl
      intro u _
      rw [b3o]
      rfl
    _≤_:=b2E s hQpos hs N a
lemma b4l {ι : Type*} (s : Finset ι) (w f g : ι→ℝ)
    (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):=by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i hi
    exact mul_nonneg (hw i hi) (sq_nonneg _)
  · intro i _
    exact le_of_eq (by ring)
noncomputable def b3 (Q : ℕ)
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) : ℝ :=
  ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
    ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma b0b {Q : ℕ}
    (f : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ)
    (hf : ∀ q χ,0≤f q χ) : 0≤b3 Q f:=by
  apply zf
  intro q _
  exact mul_nonneg (by positivity) (zf (fun χ _ => hf q χ))
lemma b2I {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    (b3 Q (fun q χ=>f q χ*g q χ))^2≤
      b3 Q (fun q χ=>f q χ^2)*
      b3 Q (fun q χ=>g q χ^2):=by
  classical
  let w : (Σ q:Fin Q,DirichletCharacter ℂ (q.val+1))→ℝ:=fun x =>
    if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
  have hw (x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1)) : 0≤w x:=by
    dsimp [w]
    split <;> positivity
  have hsum (a : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
      (∑ x : Σ q:Fin Q,DirichletCharacter ℂ (q.val+1),w x*a x.1 x.2)=
        b3 Q a:=by
    rw [Fintype.sum_sigma]
    unfold b3
    apply z4 rfl
    intro q _
    rw [Finset.mul_sum,Finset.sum_filter]
    apply z4 rfl
    intro χ _
    dsimp [w]
    split <;> simp_all
  have h:=b4l Finset.univ w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
    (fun x _ => hw x)
  rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
    ←hsum (fun q χ=>g q χ^2)]
  exact h
lemma b1C (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    (b3 Q (fun _ χ=>‖ba a χ*ba b χ‖))^2≤
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
  have h:=b2I (Q:=Q)
    (fun _ χ=>‖ba a χ‖) (fun _ χ=>‖ba b χ‖)
  simp only [norm_mul]
  exact h.trans (mul_le_mul (b0p Q M a) (b0p Q N b)
    (b0b _ (fun _ _ => sq_nonneg _))
    ((b0b _ (fun _ _ => sq_nonneg _)).trans (b0p Q M a)))
lemma b1t {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s.erase i,‖∑ n∈Finset.range N,bT ((n:ℝ)*(θ j-θ i))‖)≤
      (D:ℝ)*(harmonic D:ℝ):=by
  have h:=b0K s θ hD hsep N hi
  rw [←Finset.sum_erase_add _ _ hi] at h
  have hd : ‖∑ n∈Finset.range N,bT ((n:ℝ)*(θ i-θ i))‖=(N:ℝ) := by simp
  rw [hd] at h
  linarith
lemma b30 {q : ℕ} [NeZero q] {a b : ZMod q}
    (hab : a≠b) (m : ℤ) :
    1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
  have hz : (a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
    intro he
    have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
      sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
    exact hab (sub_eq_zero.mp h)
  have hnum : (1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by
    exact_mod_cast Int.one_le_abs hz
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he : (a.val:ℝ)/q-(b.val:ℝ)/q-m=
      ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
    push_cast
    field_simp
  rw [he,abs_div,abs_of_pos hq]
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
    zd hnum hq.le
lemma b4C {q N : ℕ} [NeZero q] (u : ZMod q) :
    bm (q:=q) (fun _:Fin N=>1) u=
      ∑ n∈Finset.range N,bT ((n:ℝ)*((u.val:ℝ)/q)):=by
  unfold bm
  rw [←Fin.sum_univ_eq_sum_range]
  apply z4 rfl
  intro n _
  rw [one_mul]
  have he : (((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u := by simp
  rw [←he]
  have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
  simp only [Int.cast_natCast] at hh
  rw [hh]
  unfold bT
  push_cast
  congr 1
  ring
lemma b19 {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤Real.sqrt q*(harmonic q:ℝ):=by
  classical
  let : NeZero q := ⟨by omega⟩
  let : Fact (1<q):=⟨hq⟩
  let θ : ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
  let f : ZMod q→ℝ:=fun u=>‖∑ n∈Finset.range N,bT ((n:ℝ)*θ u)‖
  have hr : (∑ u∈(Finset.univ : Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
    have h:=b1t Finset.univ θ (by omega : 0<q)
      (fun _ _ _ _ hne m => b30 hne m) N (Finset.mem_univ (0:ZMod q))
    simpa only [θ,ZMod.val_zero,Nat.cast_zero,zero_div,sub_zero,f] using h
  have hu : Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(Finset.univ : Finset (ZMod q)).erase 0:=by
    intro x hx
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨Units.ne_zero u,Finset.mem_univ _⟩
  have hg:=b0n (fun _:Fin N=>1) hχ
  have hnorm : ‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
      ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
    calc
      _=‖∑ u:(ZMod q)ˣ,bm (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=by
        simpa only [norm_mul,ba,one_mul] using congrArg norm hg
      _≤∑ u:(ZMod q)ˣ,‖bm (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=norm_sum_le _ _
      _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
        apply z5
        intro u _
        rw [norm_mul,b4C]
        exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
      _=∑ x∈Finset.univ.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by
        rw [Finset.sum_image Units.val_injective.injOn]
      _≤∑ x∈(Finset.univ : Finset (ZMod q)).erase 0,f x :=
        z2 hu (fun _ _ _ => norm_nonneg _)
      _≤_:=hr
  have hgn : ‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=Real.sqrt q:=by
    have hs:=b1M (b1W hχ)
    rw [←hs,Real.sqrt_sq (norm_nonneg _)]
  rw [hgn] at hnorm
  have hsq : (Real.sqrt (q:ℝ))^2=(q:ℝ):=Real.sq_sqrt (z6 _)
  have hpos : 0<Real.sqrt (q:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
  have he : (q:ℝ)*(harmonic q:ℝ)=Real.sqrt q*(Real.sqrt q*(harmonic q:ℝ)):=by
    calc
      _ = (Real.sqrt (q:ℝ))^2*(harmonic q:ℝ) := by rw [hsq]
      _ = _ := by ring
  rw [he] at hnorm
  exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b2l (g : ℕ→ℂ) (w : ℕ→ℝ) (hw : Monotone w)
    (hw0 : 0≤w 0) {B : ℝ} (hB : 0≤B) (N : ℕ)
    (hg : ∀ n≤N,‖∑ i∈Finset.range n,g i‖≤B) :
    ‖∑ i∈Finset.range N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
  have hwpos (n : ℕ) : 0≤w n:=hw0.trans (hw (Nat.zero_le n))
  have hd (n : ℕ) : 0≤w (n+1)-w n := sub_nonneg.mpr (hw (by omega))
  have he:=Finset.sum_range_by_parts w g N
  simp only [Complex.real_smul] at he
  rw [he]
  calc
    _≤‖(w (N-1):ℂ)*(∑ i∈Finset.range N,g i)‖+
        ‖∑ i∈Finset.range (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈Finset.range (i+1),g j)‖:=norm_sub_le _ _
    _≤w (N-1)*B+(∑ i∈Finset.range (N-1),(w (i+1)-w i)*B):=by
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hwpos _)]
        exact z0 (hg N le_rfl) (hwpos _)
      · refine (norm_sum_le _ _).trans (z5 ?_)
        intro i hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hd _)]
        exact z0 (hg (i+1) (by have h:=zc.mp hi; omega)) (hd _)
    _=w (N-1)*B+(w (N-1)-w 0)*B:=by
      rw [←Finset.sum_mul,Finset.sum_range_sub]
    _ ≤ _ := by nlinarith
lemma bl : Monotone (fun n:ℕ=>Real.log n):=by
  intro n m hnm
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,Real.log_zero]
    by_cases hm : m=0
    · simp [hm]
    · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast hnm)
lemma b2J {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n∈Finset.range N,(Real.log n:ℂ)*χ (n:ZMod q)‖≤
      2*Real.log N*(Real.sqrt q*(harmonic q:ℝ)):=by
  have hH : 0≤(harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hB : 0≤Real.sqrt q*(harmonic q:ℝ):=mul_nonneg (zh _) hH
  have h:=b2l (fun n=>χ (n:ZMod q)) (fun n:ℕ=>Real.log n)
    bl (by simp) hB N (fun n _ => by
      rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
      exact b19 hq hχ n)
  exact h.trans (z1
    (z0 (bl (Nat.sub_le N 1)) (by norm_num)) hB)
lemma b3L {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈Finset.Icc 1 D,a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q))‖≤
      (∑ d∈Finset.Icc 1 D,‖a d‖)*
        (2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))):=by
  calc
    _≤∑ d∈Finset.Icc 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q))‖:=norm_sum_le _ _
    _≤∑ d∈Finset.Icc 1 D,‖a d‖*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))):=by
      apply z5
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · exact (b2J hq hχ _).trans
          (z1
            (z0 (bl (Nat.add_le_add_right (Nat.div_le_self X d) 1)) (by norm_num))
            (mul_nonneg (zh _) (by exact_mod_cast (harmonic_pos (by omega : q≠0)).le)))
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [Finset.sum_mul]
lemma b4D {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (X D : ℕ) (a : ℕ→ℂ) :
    ‖∑ d∈Finset.Icc 1 D,a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖≤
      (∑ d∈Finset.Icc 1 D,‖a d‖)*(Real.sqrt q*(harmonic q:ℝ)):=by
  calc
    _≤∑ d∈Finset.Icc 1 D,‖a d*χ (d:ZMod q)*
      (∑ n∈Finset.range (X/d+1),χ (n:ZMod q))‖:=norm_sum_le _ _
    _≤∑ d∈Finset.Icc 1 D,‖a d‖*(Real.sqrt q*(harmonic q:ℝ)):=by
      apply z5
      intro d _
      rw [norm_mul,norm_mul]
      apply mul_le_mul
      · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
      · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
        exact b19 hq hχ (X/d+1)
      · exact norm_nonneg _
      · exact norm_nonneg _
    _ = _ := by rw [Finset.sum_mul]
noncomputable def b7 {N : ℕ} (a : Fin N→ℂ) : ℝ :=
  Real.sqrt (∑ n:Fin N,‖a n‖^2)
lemma bo {N : ℕ} (a : Fin N→ℂ) : 0≤b7 a:=zh _
lemma b0t {N : ℕ} (a : Fin N→ℂ) :
    b7 a^2=∑ n:Fin N,‖a n‖^2:=Real.sq_sqrt (zf (fun _ _=>sq_nonneg _))
noncomputable def b8 {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) : Fin N→ℂ :=
  fun n=>if p n then a n else 0
lemma b0c {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    b7 (b8 p a)≤b7 a:=by
  apply Real.sqrt_le_sqrt
  apply z5
  intro n _
  dsimp [b8]
  split <;> simp
lemma b0X {N : ℕ} (p : Fin N→Prop) (a : Fin N→ℂ) :
    b7 (b8 p a)^2+b7 (b8 (fun n=>¬p n) a)^2=
      b7 a^2:=by
  rw [b0t,b0t,b0t,←Finset.sum_add_distrib]
  apply z4 rfl
  intro n _
  by_cases h:p n <;> simp [b8,h]
lemma b53 {M N : ℕ} (p : Fin M→Prop) (r : Fin N→Prop)
    (a : Fin M→ℂ) (b : Fin N→ℂ) :
    b7 (b8 p a)*b7 (b8 r b)+
      b7 (b8 (fun m=>¬p m) a)*b7 (b8 (fun n=>¬r n) b) ≤
      b7 a*b7 b:=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Bool)
    (fun z=>if z then b7 (b8 p a) else b7 (b8 (fun m=>¬p m) a))
    (fun z=>if z then b7 (b8 r b) else b7 (b8 (fun n=>¬r n) b))
  simp at h
  rw [b0X,b0X,←mul_pow] at h
  exact (sq_le_sq₀ (add_nonneg (mul_nonneg (bo _) (bo _))
    (mul_nonneg (bo _) (bo _))) (mul_nonneg (bo a) (bo b))).mp h
noncomputable def bh (Q M N : ℕ) : ℝ :=
  Real.sqrt ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
    Real.sqrt ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma b03 (Q M N : ℕ) : 0≤bh Q M N:=by
  unfold bh
  positivity
lemma b1a (Q M N : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ) :
    b3 Q (fun _ χ=>‖ba a χ*ba b χ‖) ≤
      bh Q M N*b7 a*b7 b:=by
  have h:=b1C Q M N a b
  have hH : 0≤(harmonic (Q^2):ℝ):=by
    by_cases hh:Q=0
    · simp [hh]
    · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
  have hM : 0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have hN : 0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ) := by positivity
  have he : (bh Q M N*b7 a*b7 b)^2=
      (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
      (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
    rw [mul_pow,mul_pow,b0t,b0t]
    unfold bh
    rw [mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hN]
    ring
  rw [←he] at h
  exact (sq_le_sq₀ (b0b _ (fun _ _=>norm_nonneg _))
    (mul_nonneg (mul_nonneg (b03 _ _ _) (bo _))
      (bo _))).mp h
lemma b0Y {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,f q χ≤g q χ) : b3 Q f≤b3 Q g:=by
  apply z5
  intro q _
  exact z0 (z5 (fun χ _=>h q χ)) (by positivity)
lemma b06 {Q : ℕ}
    (f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    b3 Q (fun q χ=>f q χ+g q χ)=
      b3 Q f+b3 Q g:=by
  simp only [b3,Finset.sum_add_distrib,mul_add]
noncomputable def b6 {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma b31 {q M N : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (H : ℕ) :
    b6 a b t χ=
      b6 (b8 (fun m=>t m≤H) a) (b8 (fun n=>n.val<H) b) t χ+
      ba (b8 (fun m=>¬t m≤H) a) χ*
        ba (b8 (fun n=>n.val<H) b) χ+
      b6 (b8 (fun m=>¬t m≤H) a) (b8 (fun n=>¬n.val<H) b) t χ:=by
  unfold b6 ba
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply z4 rfl
  intro m _
  apply z4 rfl
  intro n _
  by_cases hm:t m≤H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
    simp [b8,hm,hn,ht] <;> (try omega) ;ring
lemma b2K {q M N L : ℕ} (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (χ : DirichletCharacter ℂ q) (hb : ∀ n,b n≠0→n.val=L) :
    b6 a b t χ=
      ba (b8 (fun m=>L<t m) a) χ*ba b χ:=by
  unfold b6 ba
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply z4 rfl
  intro m _
  apply z4 rfl
  intro n _
  by_cases hn:b n=0
  · simp [hn,b8]
  · have he:=hb n hn
    by_cases ht:L<t m <;> simp [b8,he,ht] ;ring
lemma b1Y (Q M N k L : ℕ) (a : Fin M→ℂ) (b : Fin N→ℂ)
    (t : Fin M→ℕ) (hb : ∀ n,b n≠0→L≤n.val∧n.val<L+2^k) :
    b3 Q (fun _ χ=>‖b6 a b t χ‖) ≤
      ((k:ℝ)+1)*bh Q M N*b7 a*b7 b:=by
  induction k generalizing L a b with
  | zero =>
    have he (q:Fin Q) (χ : DirichletCharacter ℂ (q.val+1)) :=
      b2K a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega : n.val=L))
    simp only [he,Nat.cast_zero,zero_add,one_mul]
    exact (b1a Q M N _ _).trans
      (z1
        (z0 (b0c _ _) (b03 _ _ _))
        (bo _))
  | succ k ih =>
    let H:=L+2^k
    let p : Fin M→Prop:=fun m=>t m≤H
    let r : Fin N→Prop:=fun n=>n.val<H
    let a₀:=b8 p a
    let a₁:=b8 (fun m=>¬p m) a
    let b₀:=b8 r b
    let b₁:=b8 (fun n=>¬r n) b
    have hb₀ : ∀ n,b₀ n≠0→L≤n.val∧n.val<L+2^k:=by
      intro n hn
      have hn' : b n≠0∧n.val<H:=by
        dsimp [b₀,b8,r] at hn
        split at hn <;> simp_all
      exact ⟨(hb n hn'.1).1,hn'.2⟩
    have hb₁ : ∀ n,b₁ n≠0→H≤n.val∧n.val<H+2^k:=by
      intro n hn
      have hn' : b n≠0∧¬n.val<H:=by
        dsimp [b₁,b8,r] at hn
        split at hn <;> simp_all
      have h:=hb n hn'.1
      simp only [pow_succ] at h
      dsimp [H]
      omega
    have hsplit:=b0Y (Q:=Q)
      (f:=fun _ χ=>‖b6 a b t χ‖)
      (g:=fun _ χ=>‖b6 a₀ b₀ t χ‖+
        ‖ba a₁ χ*ba b₀ χ‖+
        ‖b6 a₁ b₁ t χ‖) (fun _ χ=>by
          rw [b31 a b t χ H]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    rw [b06,b06] at hsplit
    have h0:=ih L a₀ b₀ hb₀
    have h1:=ih H a₁ b₁ hb₁
    have hR:=b1a Q M N a₁ b₀
    have hpair:=b53 p r a b
    have hcross : b7 a₁*b7 b₀≤b7 a*b7 b :=
      mul_le_mul (b0c _ _) (b0c _ _)
        (bo _) (bo _)
    have hC:=b03 Q M N
    have hk : 0 ≤ (k:ℝ)+1 := by positivity
    have hp:=z0 hpair (mul_nonneg hk hC)
    have hc:=z0 hcross hC
    change b7 a₀*b7 b₀+b7 a₁*b7 b₁≤_ at hpair
    change ((k:ℝ)+1)*bh Q M N*
      (b7 a₀*b7 b₀+b7 a₁*b7 b₁)≤_ at hp
    push_cast
    nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma b32 (Q M N k : ℕ) (hk : N≤2^k)
    (a : Fin M→ℂ) (b : Fin N→ℂ) (t : Fin M→ℕ) :
    b3 Q (fun _ χ=>‖b6 a b t χ‖) ≤
      ((k:ℝ)+1)*bh Q M N*b7 a*b7 b:=by
  apply b1Y Q M N k 0 a b t
  intro n _
  exact ⟨Nat.zero_le _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma b1I (X : ℕ) (F : ℕ→ℕ→ℂ) :
    (∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
      ∑ d∈Finset.Icc 1 X,∑ m∈Finset.Icc 1 (X/d),F d m:=by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩ : (d:ℕ)×ℕ))
  · rintro ⟨n,d,m⟩ hx
    obtain ⟨hn,hdm⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hn1,hnX⟩:=z9.mp hn
    obtain ⟨hdm,hn0⟩:=Nat.mem_divisorsAntidiagonal.mp hdm
    dsimp only at hn1 hnX hdm hn0
    have hd : 0<d:=by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,zero_mul] at hdm
      omega
    have hm : 0<m:=by
      by_contra hh
      have he : m=0 := by omega
      simp only [he,mul_zero] at hdm
      omega
    exact Finset.mem_sigma.mpr ⟨z9.mpr ⟨hd,by nlinarith⟩,
      z9.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).mpr (by nlinarith)⟩⟩
  · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
    have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
    have hd:d=d':=congrArg Prod.fst hv
    have hm:m=m':=congrArg Prod.snd hv
    have hn: d*m=n:=(Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hn': d'*m'=n':=(Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy).2).1
    subst d';subst m'
    have hnn:n=n':=hn.symm.trans hn'
    cases hnn;rfl
  · rintro ⟨d,m⟩ hy
    obtain ⟨hd,hm⟩:=Finset.mem_sigma.mp hy
    obtain ⟨hd1,hdX⟩:=z9.mp hd
    obtain ⟨hm1,hmX⟩:=z9.mp hm
    refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
    exact Finset.mem_sigma.mpr ⟨z9.mpr ⟨by nlinarith,
      by have h: m*d ≤ X:=(Nat.le_div_iff_mul_le hd1).mp hmX; nlinarith⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
  · intro x _;rfl
noncomputable def b0 {q : ℕ} (X : ℕ) (f : ArithmeticFunction ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n∈Finset.Icc 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma bP {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    b0 X (f*g) χ=
      ∑ d∈Finset.Icc 1 X,(f d:ℂ)*χ (d:ZMod q)*
        (∑ m∈Finset.Icc 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
  unfold b0
  calc
    _=∑ n∈Finset.Icc 1 X,∑ p∈n.divisorsAntidiagonal,
        (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
      apply z4 rfl
      intro n _
      rw [ArithmeticFunction.mul_apply]
      push_cast
      rw [Finset.sum_mul]
      apply z4 rfl
      intro p hp
      have he: p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
      rw [←he,Nat.cast_mul,map_mul]
      ring
    _=_:=by
      rw [b1I X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
      simp only [Finset.mul_sum,mul_assoc]
@[simp] theorem arithmeticCharacterSum_add {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    b0 X (f+g) χ=b0 X f χ+b0 X g χ:=by
  simp [b0,ArithmeticFunction.add_apply,add_mul,Finset.sum_add_distrib]
@[simp] theorem arithmeticCharacterSum_sub {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    b0 X (f-g) χ=b0 X f χ-b0 X g χ:=by
  unfold b0
  rw [←Finset.sum_sub_distrib]
  apply z4 rfl
  intro n _
  change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
  push_cast
  ring
lemma b3p {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    b0 X ArithmeticFunction.vonMangoldt χ=
      b0 X (b1 U ArithmeticFunction.vonMangoldt) χ+
      b0 X (b1 V ArithmeticFunction.moebius*ArithmeticFunction.log) χ-
      b0 X (b1 V ArithmeticFunction.moebius*
        b1 U ArithmeticFunction.vonMangoldt*ArithmeticFunction.zeta) χ+
      b0 X ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ:=by
  have h:=congrArg (fun f=>b0 X f χ) (b5j U V)
  simpa only [arithmeticCharacterSum_add,arithmeticCharacterSum_sub,b4,mul_assoc] using h
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b1b {N : ℕ} (a : Fin N→ℂ) {A : ℝ}
    (hA : 0≤A) (ha : ∀ n,‖a n‖≤A) : b7 a≤Real.sqrt N*A:=by
  have hh : b7 a^2≤(N:ℝ)*A^2:=by
    rw [b0t]
    calc
      _≤∑ _n:Fin N,A^2:=z5 (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
      _ = _ := by simp
  have hs : (Real.sqrt (N:ℝ))^2=(N:ℝ):=Real.sq_sqrt (z6 _)
  apply (sq_le_sq₀ (bo _) (mul_nonneg (zh _) hA)).mp
  simpa only [mul_pow,hs] using hh
noncomputable def bu (V M : ℕ) : Fin M→ℂ :=
  fun m=>if V<m.val then (ArithmeticFunction.moebius m.val:ℂ) else 0
noncomputable def bw (U N : ℕ) : Fin N→ℂ :=
  fun n=>(b4 U n.val:ℂ)
lemma b33 (V M : ℕ) (m : Fin M) :
    ‖bu V M m‖≤1:=by
  unfold bu
  split_ifs
  · rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
  · simp
lemma b34 (V M : ℕ) :
    b7 (bu V M)≤Real.sqrt M:=by
  simpa only [mul_one] using b1b (bu V M)
    zero_le_one (b33 V M)
lemma b2L (U N : ℕ) (n : Fin N) :
    ‖bw U N n‖≤Real.log N:=by
  rw [bw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (b2b _ _)]
  exact (b2c _ _).trans (bl n.isLt.le)
lemma b2M (U N : ℕ) :
    b7 (bw U N)≤Real.sqrt N*Real.log N:=by
  apply b1b _ _ (b2L U N)
  simpa using bl (Nat.zero_le N)
lemma b3M (Q X U V M N k : ℕ) (hk : N≤2^k)
    (p : Fin M→Prop) (r : Fin N→Prop) :
    b3 Q (fun _ χ=>‖b6
      (b8 p (bu V M))
      (b8 r (bw U N)) (fun m=>X/m.val+1) χ‖) ≤
      ((k:ℝ)+1)*bh Q M N*Real.sqrt M*(Real.sqrt N*Real.log N):=by
  have h:=b32 Q M N k hk
    (b8 p (bu V M))
    (b8 r (bw U N)) (fun m=>X/m.val+1)
  apply h.trans
  have hC : 0≤((k:ℝ)+1)*bh Q M N :=
    mul_nonneg (by positivity) (b03 _ _ _)
  apply mul_le_mul
  · exact z0
      ((b0c _ _).trans (b34 _ _)) hC
  · exact (b0c _ _).trans (b2M _ _)
  · exact bo _
  · exact mul_nonneg hC (zh _)
lemma bR {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) (hF : F 0=0) (N : ℕ) :
    (∑ n∈Finset.Icc 1 N,F n)=∑ n∈Finset.range (N+1),F n:=by
  apply Finset.sum_subset
  · intro n hn
    have h:=z9.mp hn
    exact zc.mpr (by omega)
  · intro n hn hn'
    have h:=zc.mp hn
    have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
    have he:n=0:=by omega
    simpa [he] using hF
lemma b1N {E : Type*} [AddCommMonoid E]
    (F : ℕ→E) {N K : ℕ} (hK : K≤N) :
    (∑ n∈Finset.range (N+1),if n<K+1 then F n else 0)=
      ∑ n∈Finset.range (K+1),F n:=by
  rw [←Finset.sum_filter]
  congr 1
  ext n
  simp only [z8,zc]
  omega
lemma b0C {q : ℕ} (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    b0 X (f*g) χ=
      b6 (fun m:Fin (X+1)=>(f m.val:ℂ))
        (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:=by
  rw [bP]
  rw [bR (fun d=>(f d:ℂ)*χ (d:ZMod q)*
    (∑ m∈Finset.Icc 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
  have he : b6 (fun m:Fin (X+1)=>(f m.val:ℂ))
      (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
      ∑ m∈Finset.range (X+1),∑ n∈Finset.range (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
    unfold b6
    trans ∑ m:Fin (X+1),∑ n∈Finset.range (X+1),
      if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply z4 rfl
      intro m _
      exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
        if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈Finset.range (X+1),
        if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  apply z4 rfl
  intro m _
  rw [bR (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [←b1N (fun n=>(g n:ℂ)*χ (n:ZMod q)) (Nat.div_le_self X m)]
  rw [Finset.mul_sum]
  apply z4 rfl
  intro n _
  split_ifs <;> ring
lemma b2N {q : ℕ} (X U V : ℕ) (χ : DirichletCharacter ℂ q) :
    b0 X
      ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ=
      b6 (bu V (X+1))
        (bw U (X+1)) (fun m=>X/m.val+1) χ:=by
  rw [b0C]
  congr 1
  funext m
  change (((ArithmeticFunction.moebius m.val:ℝ)-
    (if m.val≤V then (ArithmeticFunction.moebius m.val:ℝ) else 0):ℝ):ℂ)=_
  by_cases hm:m.val≤V
  · simp [bu,hm,not_lt_of_ge hm]
  · simp [bu,hm,lt_of_not_ge hm]
noncomputable def b04 (X : ℕ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n∈Finset.Icc 1 X,|f n|
lemma b35 {q : ℕ} (X : ℕ)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    ‖b0 X f χ‖≤b04 X f:=by
  apply (norm_sum_le _ _).trans
  apply z5
  intro n _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma b0H (X D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ}
    (hA : 0≤A) (hf : ∀ n∈Finset.Icc 1 D,|f n|≤A) :
    b04 X (b1 D f)≤(D:ℝ)*A:=by
  have he : b04 X (b1 D f)=
      ∑ n∈(Finset.Icc 1 X).filter (fun n=>n≤D),|f n|:=by
    simp only [b04,arithmeticCutoff_apply,Finset.sum_filter]
    apply z4 rfl
    intro n _
    split_ifs <;> simp
  rw [he]
  have hs : (Finset.Icc 1 X).filter (fun n=>n≤D)⊆Finset.Icc 1 D:=by
    intro n hn
    obtain ⟨hn,hnD⟩:=z8.mp hn
    exact z9.mpr ⟨(z9.mp hn).1,hnD⟩
  calc
    _≤∑ _n∈(Finset.Icc 1 X).filter (fun n=>n≤D),A :=
      z5 (fun n hn=>hf n (hs hn))
    _ = (((Finset.Icc 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A := by simp
    _≤(D:ℝ)*A:=by
      apply z1 _ hA
      exact_mod_cast (by simpa using Finset.card_le_card hs)
lemma b0E {q : ℕ} (hq : 1<q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖b0 X (f*ArithmeticFunction.log) χ‖ ≤
      b04 X f*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ))):=by
  rw [bP]
  have he (d : ℕ) : (∑ n∈Finset.Icc 1 (X/d),
      (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
      ∑ n∈Finset.range (X/d+1),(Real.log n:ℂ)*χ (n:ZMod q):=by
    exact bR _ (by simp) _
  simp only [he]
  have h:=b3L hq hχ X X (fun d=>(f d:ℂ))
  simpa only [b04,Complex.norm_real,Real.norm_eq_abs] using h
lemma b0D {q : ℕ} (hq : 1<q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X : ℕ) (f : ArithmeticFunction ℝ) :
    ‖b0 X (f*(ArithmeticFunction.zeta:ArithmeticFunction ℝ)) χ‖ ≤
      b04 X f*(Real.sqrt q*(harmonic q:ℝ)):=by
  rw [bP]
  have he (d : ℕ) : (∑ n∈Finset.Icc 1 (X/d),
      ((ArithmeticFunction.zeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
      ∑ n∈Finset.range (X/d+1),χ (n:ZMod q):=by
    trans ∑ n∈Finset.Icc 1 (X/d),χ (n:ZMod q)
    · apply z4 rfl
      intro n hn
      have hn0:n≠0:=by have h:=(z9.mp hn).1; omega
      simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
    · exact bR _ (by simpa using χ.map_zero' (by omega)) _
  simp only [he]
  have h:=b4D hq hχ X X (fun d=>(f d:ℂ))
  simpa only [b04,Complex.norm_real,Real.norm_eq_abs] using h
lemma b36 (U V n : ℕ) (f g : ArithmeticFunction ℝ)
    (hn : U*V<n) : (b1 U f*b1 V g) n=0:=by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have he:p.1*p.2=n:=(Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h1:p.1≤U
  · by_cases h2:p.2≤V
    · have h:=Nat.mul_le_mul h1 h2
      omega
    · simp [arithmeticCutoff_apply,h2]
  · simp [arithmeticCutoff_apply,h1]
lemma b2m (U V n : ℕ) :
    |(b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      b1 U ArithmeticFunction.vonMangoldt) n|≤Real.log n:=by
  rw [ArithmeticFunction.mul_apply]
  calc
    _≤∑ p∈n.divisorsAntidiagonal,
        |b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ) p.1*
          b1 U ArithmeticFunction.vonMangoldt p.2|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ p∈n.divisorsAntidiagonal,ArithmeticFunction.vonMangoldt p.2:=by
      apply z5
      intro p _
      rw [abs_mul]
      have hm: |b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ) p.1|≤1:=by
        rw [arithmeticCutoff_apply]
        split_ifs
        · rw [ArithmeticFunction.intCoe_apply]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
        · simp
      have hl: |b1 U ArithmeticFunction.vonMangoldt p.2| ≤
          ArithmeticFunction.vonMangoldt p.2:=by
        rw [arithmeticCutoff_apply]
        split_ifs
        · exact (abs_of_nonneg z7).le
        · simp
      exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _=_:=by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>ArithmeticFunction.vonMangoldt d),
        ArithmeticFunction.vonMangoldt_sum]
lemma b2n (D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ n,D<n→f n=0) : b1 D f=f:=by
  ext n
  by_cases hn:n≤D
  · simp [arithmeticCutoff_apply,hn]
  · simp [arithmeticCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma b4E (X U : ℕ) :
    b04 X (b1 U ArithmeticFunction.vonMangoldt)≤(U:ℝ)*Real.log U:=by
  apply b0H
  · simpa using bl (Nat.zero_le U)
  · intro n hn
    rw [abs_of_nonneg z7]
    exact ArithmeticFunction.vonMangoldt_le_log.trans (bl (z9.mp hn).2)
lemma b5g (X V : ℕ) :
    b04 X (b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ))≤V:=by
  have h:=b0H X V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)
    zero_le_one (fun n _=>by
      rw [ArithmeticFunction.intCoe_apply]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
  simpa only [mul_one] using h
lemma b3q (X U V : ℕ) :
    b04 X (b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      b1 U ArithmeticFunction.vonMangoldt)≤(V*U:ℕ)*Real.log (V*U:ℕ):=by
  let f:=b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
    b1 U ArithmeticFunction.vonMangoldt
  have he : b1 (V*U) f=f :=
    b2n _ _ (fun n hn=>b36 V U n _ _ hn)
  change b04 X f≤_
  rw [←he]
  apply b0H
  · simpa using bl (Nat.zero_le (V*U))
  · intro n hn
    exact (b2m U V n).trans (bl (z9.mp hn).2)
lemma b4e {q : ℕ} (hq : 1<q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X U V : ℕ) :
    ‖b0 X ArithmeticFunction.vonMangoldt χ‖ ≤
      (U:ℝ)*Real.log U+
      (V:ℝ)*(2*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ)))+
      ((V*U:ℕ)*Real.log (V*U:ℕ))*(Real.sqrt q*(harmonic q:ℝ))+
      ‖b6 (bu V (X+1))
        (bw U (X+1)) (fun m=>X/m.val+1) χ‖:=by
  have hH : 0 ≤ (harmonic q:ℝ) := by exact_mod_cast (harmonic_pos (by omega : q≠0)).le
  have hK : 0≤Real.sqrt q*(harmonic q:ℝ):=mul_nonneg (zh _) hH
  have hL : 0≤(2:ℝ)*Real.log (X+1:ℕ)*(Real.sqrt q*(harmonic q:ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
  have h0:=(b35 X (b1 U ArithmeticFunction.vonMangoldt) χ).trans
    (b4E X U)
  have h1:=(b0E hq hχ X
    (b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ))).trans
      (z1 (b5g X V) hL)
  have h2:=(b0D hq hχ X
    (b1 V (ArithmeticFunction.moebius:ArithmeticFunction ℝ)*
      b1 U ArithmeticFunction.vonMangoldt)).trans
      (z1 (b3q X U V) hK)
  rw [b3p,b2N]
  apply le_trans (norm_add_le _ _)
  apply add_le_add _ le_rfl
  apply le_trans (norm_sub_le _ _)
  apply add_le_add _ h2
  exact (norm_add_le _ _).trans (add_le_add h0 h1)
noncomputable def bz {q : ℕ} (X D E : ℕ)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m∈Finset.Ico D E,a m*χ (m:ZMod q)*
    (∑ n∈Finset.range (X/m+1),b n*χ (n:ZMod q))
lemma b3r {q : ℕ} (X D E : ℕ) (hD : 0<D)
    (a b : ℕ→ℂ) (χ : DirichletCharacter ℂ q) :
    bz X D E a b χ=
      b6 (b8 (fun m:Fin E=>D≤m.val) (fun m=>a m.val))
        (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:=by
  classical
  have hf : (Finset.range E).filter (fun m=>D≤m)=Finset.Ico D E:=by
    ext m
    simp only [z8,zc,za]
    omega
  have he : b6
      (b8 (fun m:Fin E=>D≤m.val) (fun m=>a m.val))
      (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
      ∑ m∈Finset.range E,∑ n∈Finset.range (X/D+1),
        if n<X/m+1 then (if D≤m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
    unfold b6 b8
    trans ∑ m:Fin E,∑ n∈Finset.range (X/D+1),
      if n<X/m.val+1 then (if D≤m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
    · apply z4 rfl
      intro m _
      by_cases hm:D≤m.val <;>
        simpa only [hm,ite_true,ite_false] using
          (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
            if n<X/m.val+1 then (if D≤m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
    · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈Finset.range (X/D+1),
        if n<X/m+1 then (if D≤m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
  rw [he]
  unfold bz
  rw [←hf,Finset.sum_filter]
  apply z4 rfl
  intro m _
  by_cases hm:D≤m
  · simp only [hm,ite_true]
    rw [←b1N (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
    rw [Finset.mul_sum]
    apply z4 rfl
    intro n _
    split_ifs <;> ring
  · simp [hm]
lemma b54 {A : Type*} [AddCommMonoid A] (F : ℕ→A) (k : ℕ) :
    (∑ m∈Finset.Ico 1 (2^k),F m)=
      ∑ j∈Finset.range k,∑ m∈Finset.Ico (2^j) (2^(j+1)),F m:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih,Finset.sum_Ico_consecutive]
    · exact one_le_pow₀ (by omega)
    · exact pow_le_pow_right₀ (by omega) (Nat.le_succ k)
lemma b3h (Q X U V D E k : ℕ) (hD : 0<D)
    (hk : X/D+1≤2^k) :
    b3 Q (fun _ χ=>‖bz X D E
      (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(b4 U n:ℂ)) χ‖) ≤
      ((k:ℝ)+1)*bh Q E (X/D+1)*Real.sqrt E*
        (Real.sqrt ((X/D+1:ℕ):ℝ)*Real.log ((X/D+1:ℕ):ℝ)):=by
  have h:=b3M Q X U V E (X/D+1) k hk
    (fun m=>D≤m.val) (fun _=>True)
  have hr : b8 (fun _ : Fin (X/D+1)=>True)
      (bw U (X/D+1))=bw U (X/D+1):=by
    funext n
    simp [b8]
  rw [hr] at h
  have he : (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖bz X D E
      (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(b4 U n:ℂ)) χ‖)=
      (fun (_q : Fin Q) (χ : DirichletCharacter ℂ (_q.val+1))=>‖b6
        (b8 (fun m:Fin E=>D≤m.val) (bu V E))
        (bw U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
    funext q χ
    rw [b3r X D E hD]
    rfl
  rw [he]
  exact h
lemma b4F {q : ℕ} (X E : ℕ) (hE : X+1≤E)
    (a b : ℕ→ℂ) (hb : b 0=0) (χ : DirichletCharacter ℂ q) :
    bz X 1 (X+1) a b χ=bz X 1 E a b χ:=by
  unfold bz
  apply Finset.sum_subset
  · intro m hm
    exact za.mpr ⟨(za.mp hm).1,
      ((za.mp hm).2).trans_le hE⟩
  · intro m hm hm'
    have hx : X<m:=by
      have h:=za.mp hm
      have hh : ¬(1 ≤ m ∧ m < X+1) := by simpa only [za] using hm'
      omega
    simp [Nat.div_eq_of_lt hx,hb]
lemma b0L {q : ℕ} (X k : ℕ)
    (hk : X+1≤2^k) (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    b0 X (f*g) χ=
      ∑ j∈Finset.range k,bz X (2^j) (2^(j+1))
        (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
  rw [bP]
  have he : (∑ m∈Finset.Icc 1 X,(f m:ℂ)*χ (m:ZMod q)*
      ∑ n∈Finset.Icc 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
      bz X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
    unfold bz
    rw [show Finset.Ico 1 (X+1)=Finset.Icc 1 X by ext m; simp]
    apply z4 rfl
    intro m _
    rw [bR (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
  rw [he,b4F X (2^k) hk _ _ (by simp)]
  exact b54 _ k
lemma b4G {q : ℕ} (X U V k : ℕ) (hk : X+1≤2^k)
    (χ : DirichletCharacter ℂ q) :
    b0 X
      ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ=
      ∑ j∈Finset.range k,bz X (2^j) (2^(j+1))
        (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
        (fun n=>(b4 U n:ℂ)) χ:=by
  rw [b0L X k hk]
  have hf : (fun m=>(((ArithmeticFunction.moebius-
        b1 V ArithmeticFunction.moebius):ArithmeticFunction ℝ) m:ℂ))=
      (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0):=by
    funext m
    change (((ArithmeticFunction.moebius m:ℝ)-
      (if m≤V then (ArithmeticFunction.moebius m:ℝ) else 0):ℝ):ℂ)=_
    by_cases hm:m≤V
    · simp [hm,not_lt_of_ge hm]
    · simp [hm,lt_of_not_ge hm]
  rw [hf]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b3s {ι : Type*} (Q : ℕ) (s : Finset ι)
    (f : ι→(q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ) :
    b3 Q (fun q χ=>∑ i∈s,f i q χ)=
      ∑ i∈s,b3 Q (f i):=by
  induction s using Finset.cons_induction with
  | empty => simp [b3]
  | cons a s ha ih =>
    simp only [Finset.sum_cons,b06,ih]
lemma b1Z {q : ℕ} (X U V D E : ℕ)
    (hE : E≤V+1) (χ : DirichletCharacter ℂ q) :
    bz X D E
      (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(b4 U n:ℂ)) χ=0:=by
  apply Finset.sum_eq_zero
  intro m hm
  have h:=za.mp hm
  have hn:¬V < m:=by omega
  simp [hn]
lemma b1S {q : ℕ} (X U V D E : ℕ)
    (hD : 0<D) (hU : X/D≤U) (χ : DirichletCharacter ℂ q) :
    bz X D E
      (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
      (fun n=>(b4 U n:ℂ)) χ=0:=by
  apply Finset.sum_eq_zero
  intro m hm
  have hmD: D≤m:=(za.mp hm).1
  have hnU:X/m≤U:=(Nat.div_le_div_left hmD hD).trans hU
  have hz:(∑ n∈Finset.range (X/m+1),(b4 U n:ℂ)*χ (n:ZMod q))=0:=by
    apply Finset.sum_eq_zero
    intro n hn
    have hnle:n ≤ U:=by have h:=zc.mp hn; omega
    simp [b1A hnle]
  rw [hz,mul_zero]
lemma b37 {q : ℕ} (X U V k : ℕ) (hk : X+1≤2^k)
    (χ : DirichletCharacter ℂ q) :
    b0 X
      ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ=
      ∑ j∈(Finset.range k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
        bz X (2^j) (2^(j+1))
          (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
          (fun n=>(b4 U n:ℂ)) χ:=by
  rw [b4G X U V k hk]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hj'
  have hneg:¬(V+1<2^(j+1)∧U<X/2^j):=by
    simpa only [z8,hj,true_and] using hj'
  by_cases hl:V+1<2^(j+1)
  · exact b1S X U V (2^j) (2^(j+1))
      (pow_pos (by omega) _) (by omega) χ
  · exact b1Z X U V (2^j) (2^(j+1)) (by omega) χ
lemma b3t (Q X U V k : ℕ) (hk : X+1≤2^k) :
    b3 Q (fun _ χ=>‖b0 X
      ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ‖) ≤
      ∑ j∈(Finset.range k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
        ((k:ℝ)+1)*bh Q (2^(j+1)) (X/2^j+1)*
          Real.sqrt ((2^(j+1):ℕ):ℝ)*
            (Real.sqrt ((X/2^j+1:ℕ):ℝ)*Real.log ((X/2^j+1:ℕ):ℝ)):=by
  have h:=b0Y (Q:=Q)
    (f:=fun _ χ=>‖b0 X
      ((ArithmeticFunction.moebius-b1 V ArithmeticFunction.moebius)*
        b4 U) χ‖)
    (g:=fun _ χ=>∑ j∈(Finset.range k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
      ‖bz X (2^j) (2^(j+1))
        (fun m=>if V<m then (ArithmeticFunction.moebius m:ℂ) else 0)
        (fun n=>(b4 U n:ℂ)) χ‖) (fun _ χ=>by
          rw [b37 X U V k hk]
          exact norm_sum_le _ _)
  rw [b3s] at h
  apply h.trans
  apply z5
  intro j _
  exact b3h Q X U V (2^j) (2^(j+1)) k
    (pow_pos (by omega) _) ((Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans hk)
lemma b1m {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    Real.sqrt (a+b)≤Real.sqrt a+Real.sqrt b:=by
  apply (sq_le_sq₀ (zh _) (add_nonneg (zh _) (zh _))).mp
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb,zh a,zh b]
lemma b4f {m n z : ℝ} (hm : 0≤m) (hn : 0≤n) (hz : 0≤z) :
    (Real.sqrt (m+z)*Real.sqrt (n+z))*Real.sqrt m*Real.sqrt n ≤
      m*n+Real.sqrt z*(m*Real.sqrt n+n*Real.sqrt m)+z*Real.sqrt m*Real.sqrt n:=by
  have h:=mul_le_mul (b1m hm hz) (b1m hn hz)
    (zh _) (by positivity : 0 ≤ Real.sqrt m+Real.sqrt z)
  calc
    _≤((Real.sqrt m+Real.sqrt z)*(Real.sqrt n+Real.sqrt z))*Real.sqrt m*Real.sqrt n :=
      z1 (z1 h (zh _)) (zh _)
    _=(Real.sqrt m)^2*(Real.sqrt n)^2+
        Real.sqrt z*((Real.sqrt m)^2*Real.sqrt n+(Real.sqrt n)^2*Real.sqrt m)+
        (Real.sqrt z)^2*Real.sqrt m*Real.sqrt n := by ring
    _ = _ := by rw [Real.sq_sqrt hm,Real.sq_sqrt hn,Real.sq_sqrt hz]
lemma b0S {a b x : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : 0≤x) (hab : a*b≤4*x) :
    Real.sqrt a*Real.sqrt b≤2*Real.sqrt x:=by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hx]
  norm_num
  exact hab
lemma b2o {m n x t z : ℝ}
    (hm : 0≤m) (hn : 0≤n) (hx : 0≤x) (ht : 0<t) (hz : 0≤z)
    (hmn : m*n≤4*x) (hmt : m*t≤4*x) (hnt : n*t≤4*x) :
    (Real.sqrt (m+z)*Real.sqrt (n+z))*Real.sqrt m*Real.sqrt n ≤
      4*x+Real.sqrt z*(8*x/Real.sqrt t)+z*(2*Real.sqrt x):=by
  have hmn':=b0S hm hn hx hmn
  have hmt':=b0S hm ht.le hx hmt
  have hnt':=b0S hn ht.le hx hnt
  have hcross : (m*Real.sqrt n+n*Real.sqrt m)*Real.sqrt t≤8*x:=by
    calc
      _=(Real.sqrt m*Real.sqrt n)*
          (Real.sqrt m*Real.sqrt t+Real.sqrt n*Real.sqrt t):=by
        calc
          _=((Real.sqrt m)^2*Real.sqrt n+(Real.sqrt n)^2*Real.sqrt m)*Real.sqrt t:=by
            rw [Real.sq_sqrt hm,Real.sq_sqrt hn]
          _ = _ := by ring
      _≤(2*Real.sqrt x)*(4*Real.sqrt x) :=
        mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hx]
  have hc : m*Real.sqrt n+n*Real.sqrt m≤8*x/Real.sqrt t :=
    (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
  apply (b4f hm hn hz).trans
  simpa only [mul_assoc] using
    (add_le_add (add_le_add hmn (z0 hc (zh _)))
      (z0 hmn' hz))
lemma b3N (X T j : ℕ)
    (hleft : T+1<2^(j+1)) (hright : T<X/2^j) :
    (2^(j+1))*(X/2^j+1)≤4*X ∧
    (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:=by
  have hD : 0 < 2^j := pow_pos (by omega) _
  have hprod : (T+1)*2^j ≤ X := (Nat.le_div_iff_mul_le hD).mp (by omega)
  have hX : 2^j ≤ X := by nlinarith
  have hdiv:=Nat.div_mul_le_self X (2^j)
  have hpow : 2^(j+1)=2*2^j := by rw [pow_succ]; omega
  have harea : (2^(j+1))*(X/2^j+1) ≤ 4*X := by rw [hpow]; nlinarith
  refine ⟨harea,?_,?_⟩
  · rw [hpow]
    nlinarith
  · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
noncomputable def bF (Q X T : ℕ) : ℝ :=
  let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
  4*(X:ℝ)+Real.sqrt z*(8*(X:ℝ)/Real.sqrt (T+1:ℕ))+z*(2*Real.sqrt X)
lemma b0d (n : ℕ) : 0≤(harmonic n:ℝ):=by
  by_cases hn:n=0
  · simp [hn]
  · exact_mod_cast (harmonic_pos hn).le
lemma b0Z (Q X T : ℕ) : 0≤bF Q X T:=by
  have hh:=b0d (Q^2)
  unfold bF
  positivity
lemma b2O (Q X T j : ℕ)
    (hleft : T+1<2^(j+1)) (hright : T<X/2^j) :
    bh Q (2^(j+1)) (X/2^j+1)*
      Real.sqrt ((2^(j+1):ℕ):ℝ)*Real.sqrt ((X/2^j+1:ℕ):ℝ) ≤
        bF Q X T:=by
  obtain ⟨hmn,hmt,hnt⟩:=b3N X T j hleft hright
  apply b2o (z6 _) (z6 _)
    (z6 _) (by positivity) (mul_nonneg (sq_nonneg _) (b0d _))
  · exact_mod_cast hmn
  · exact_mod_cast hmt
  · exact_mod_cast hnt
lemma b20 (Q X T k : ℕ) (hk : X+1≤2^k) :
    b3 Q (fun _ χ=>‖b0 X
      ((ArithmeticFunction.moebius-b1 T ArithmeticFunction.moebius)*
        b4 T) χ‖) ≤
      (k:ℝ)*((k:ℝ)+1)*bF Q X T*Real.log (X+1:ℕ):=by
  apply (b3t Q X T T k hk).trans
  let K:=((k:ℝ)+1)*bF Q X T*Real.log (X+1:ℕ)
  have hK : 0≤K:=mul_nonneg
    (mul_nonneg (by positivity) (b0Z _ _ _))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X+1 by omega)))
  apply le_trans (b:=∑ _j∈(Finset.range k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
  · apply z5
    intro j hj
    obtain ⟨hl,hr⟩:=(z8.mp hj).2
    have hb:=b2O Q X T j hl hr
    have hlog : Real.log ((X/2^j+1:ℕ):ℝ)≤Real.log (X+1:ℕ) :=
      bl (Nat.add_le_add_right (Nat.div_le_self _ _) 1)
    have hlog0 : 0≤Real.log ((X/2^j+1:ℕ):ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
    calc
      _=((k:ℝ)+1)*(bh Q (2^(j+1)) (X/2^j+1)*
          Real.sqrt ((2^(j+1):ℕ):ℝ)*Real.sqrt ((X/2^j+1:ℕ):ℝ))*
            Real.log ((X/2^j+1:ℕ):ℝ) := by ring
      _ ≤ K := mul_le_mul (z0 hb (by positivity)) hlog hlog0
        (mul_nonneg (by positivity) (b0Z _ _ _))
  · rw [Finset.sum_const,nsmul_eq_mul]
    have hc : (((Finset.range k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤k:=by
      exact_mod_cast (Finset.card_filter_le (Finset.range k) _).trans_eq (Finset.card_range k)
    exact (z1 hc hK).trans_eq (by dsimp [K]; ring)
lemma b1g {Q : ℕ}
    {f g : (q:Fin Q)→DirichletCharacter ℂ (q.val+1)→ℝ}
    (h : ∀ q χ,χ.IsPrimitive→f q χ≤g q χ) :
    b3 Q f≤b3 Q g:=by
  apply z5
  intro q _
  apply z0 _ (by positivity)
  apply z5
  intro χ hχ
  exact h q χ (z8.mp hχ).2
lemma b1J (Q : ℕ) {A : ℝ} (hA : 0≤A) :
    b3 Q (fun _ _=>A)≤(Q:ℝ)^2*A:=by
  classical
  calc
    _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
      apply z5
      intro q _
      let d:=q.val+1
      have hd:0 < d:=by dsimp [d]; omega
      let : NeZero d:=⟨by omega⟩
      have hphi:0 < (d.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hd
      have hcard:Fintype.card (DirichletCharacter ℂ d)=d.totient:=by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      have hnum:(((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive).card:ℝ)≤d.totient:=by
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ d)) _).trans_eq
          (by rw [Finset.card_univ,hcard])
      change (d:ℝ)/d.totient*(∑ _χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,A)≤_
      rw [Finset.sum_const,nsmul_eq_mul]
      calc
        _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
          z0 (z1 hnum hA) (by positivity)
        _ = (d:ℝ)*A := by field_simp
        _ ≤ (Q:ℝ)*A := z1 (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
    _ = _ := by simp; ring
noncomputable def bi (Q X T : ℕ) : ℝ :=
  let K:=Real.sqrt Q*(1+Real.log Q)
  (T:ℝ)*Real.log T+(T:ℝ)*(2*Real.log (X+1:ℕ)*K)+
    ((T*T:ℕ)*Real.log (T*T:ℕ))*K
lemma bA (n : ℕ) : 0≤Real.log (n:ℝ):=by
  simpa using bl (Nat.zero_le n)
lemma b00 (Q X T : ℕ) : 0≤bi Q X T:=by
  have hQ:=bA Q
  have hT:=bA T
  have hX:=bA (X+1)
  have hTT:=bA (T*T)
  unfold bi
  positivity
lemma b40 {q Q : ℕ} (hqQ : q≤Q) :
    Real.sqrt q*(harmonic q:ℝ)≤Real.sqrt Q*(1+Real.log Q):=by
  apply mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hqQ))
    ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (bl hqQ)))
    (b0d _) (zh _)
lemma b2d {q Q : ℕ} (hq : 1<q) (hqQ : q≤Q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (X T : ℕ) :
    ‖b0 X ArithmeticFunction.vonMangoldt χ‖ ≤
      bi Q X T+
      ‖b0 X
        ((ArithmeticFunction.moebius-b1 T ArithmeticFunction.moebius)*
          b4 T) χ‖:=by
  rw [b2N]
  apply (b4e hq hχ X T T).trans
  apply add_le_add_left
  unfold bi
  apply add_le_add
  · apply add_le_add_right
    exact z0 (z0 (b40 hqQ)
      (mul_nonneg (by norm_num) (bA _))) (z6 _)
  · exact z0 (b40 hqQ)
      (mul_nonneg (z6 _) (bA _))
lemma b2P (Q X T k : ℕ) (hk : X+1≤2^k) :
    b3 Q (fun q χ=>if 1<q.val+1 then
      ‖b0 X ArithmeticFunction.vonMangoldt χ‖ else 0) ≤
      (Q:ℝ)^2*bi Q X T+
        (k:ℝ)*((k:ℝ)+1)*bF Q X T*Real.log (X+1:ℕ):=by
  have h:=b1g (Q:=Q)
    (f:=fun q χ=>if 1<q.val+1 then ‖b0 X ArithmeticFunction.vonMangoldt χ‖ else 0)
    (g:=fun _ χ=>bi Q X T+
      ‖b0 X
        ((ArithmeticFunction.moebius-b1 T ArithmeticFunction.moebius)*
          b4 T) χ‖) (fun q χ hχ=>by
      by_cases hq:1<q.val+1
      · rw [if_pos hq]
        exact b2d hq (by omega) hχ X T
      · rw [if_neg hq]
        exact add_nonneg (b00 _ _ _) (norm_nonneg _))
  rw [b06] at h
  exact h.trans (add_le_add (b1J _ (b00 _ _ _))
    (b20 Q X T k hk))
lemma b5l {q : ℕ} (hq : 1<q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1:=by
  let : NeZero q:=⟨by omega⟩
  intro he
  have hc:=hχ
  rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
  omega
lemma b44 {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) :
    bt (X:ℝ) χ=b0 X ArithmeticFunction.vonMangoldt χ:=by
  have he : Finset.Ioc 0 X=Finset.Icc 1 X := by ext n; simp; omega
  simp only [bt,b0,Nat.floor_natCast,he,mul_comm]
lemma b1h (X : ℕ) {q : ℕ} (hq : 1<q) :
    bd (X:ℝ) q=
      ∑ χ∈(Finset.univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.IsPrimitive,
        ‖b0 X ArithmeticFunction.vonMangoldt χ‖:=by
  apply z4 rfl
  intro χ hχ
  rw [b5,if_neg (b5l hq (z8.mp hχ).2),
    sub_zero,b44]
lemma b4m {A : Type*} [AddCommMonoid A] (F : ℕ→A) (Q : ℕ) :
    (∑ d∈Finset.Icc 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
  classical
  apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=z9.mp hd; omega⟩:Fin Q))
  · intro d hd
    exact Finset.mem_univ _
  · intro a ha b hb he
    have hh:=congrArg Fin.val he
    have h1:=z9.mp ha
    have h2:=z9.mp hb
    dsimp at hh
    omega
  · intro q _
    refine ⟨q.val+1,z9.mpr ⟨by omega,by omega⟩,?_⟩
    apply Fin.ext
    simp
  · intro d hd
    have h:=z9.mp hd
    simp only [show d-1+1=d by omega]
lemma b1D (Q X T k R : ℕ) (hR : 1≤R)
    (hk : X+1≤2^k) :
    (R:ℝ)*(∑ d∈Finset.Ioc R Q,bd (X:ℝ) d/(d.totient:ℝ)) ≤
      (Q:ℝ)^2*bi Q X T+
        (k:ℝ)*((k:ℝ)+1)*bF Q X T*Real.log (X+1:ℕ):=by
  have hf : (Finset.Icc 1 Q).filter (fun d=>R<d)=Finset.Ioc R Q:=by
    ext d
    simp only [z8,z9,zb]
    omega
  have he : (∑ d∈Finset.Ioc R Q,bd (X:ℝ) d/(d.totient:ℝ))=
      ∑ q:Fin Q,if R<q.val+1 then bd (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
    rw [←hf,Finset.sum_filter,b4m]
  rw [he,Finset.mul_sum]
  apply le_trans (b:=b3 Q (fun q χ=>if 1<q.val+1 then
    ‖b0 X ArithmeticFunction.vonMangoldt χ‖ else 0))
  · apply z5
    intro q _
    by_cases hq:R<q.val+1
    · have hq1:1 < q.val+1:=by omega
      simp only [if_pos hq,if_pos hq1]
      rw [←b1h X hq1]
      have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
      calc
        _≤((q.val+1:ℕ):ℝ)*(bd (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
          z1 (by exact_mod_cast hq.le)
            (div_nonneg (b1k _ _) (z6 _))
        _ = _ := by ring
    · simp only [if_neg hq,mul_zero]
      apply mul_nonneg (by positivity)
      apply zf
      intro χ _
      split_ifs <;> positivity
  · exact b2P Q X T k hk
lemma b4n {Q P : ℕ} (hQP : Q≤P) (X T : ℕ) :
    bi Q X T≤bi P X T:=by
  have hK : Real.sqrt Q*(1+Real.log Q)≤Real.sqrt P*(1+Real.log P) :=
    mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hQP))
      (add_le_add le_rfl (bl hQP))
      (by have h:=bA Q; positivity) (zh _)
  unfold bi
  exact add_le_add (add_le_add le_rfl
    (z0 (z0 hK
      (mul_nonneg (by norm_num) (bA _))) (z6 _)))
    (z0 hK (mul_nonneg (z6 _) (bA _)))
noncomputable def bf (Q : ℕ) : ℝ:=1+Real.log (Q^2:ℕ)
lemma b0q (Q : ℕ) : 0<bf Q:=by
  unfold bf
  have h:=bA (Q^2)
  linarith
lemma b4H {q Q : ℕ} (hqQ : q≤Q) :
    (harmonic (q^2):ℝ)≤bf Q:=by
  exact (harmonic_le_one_add_log _).trans
    (add_le_add le_rfl (bl (Nat.pow_le_pow_left hqQ 2)))
noncomputable def be (Q X T R k : ℕ) : ℝ :=
  2*(Q:ℝ)*bi Q X T+
    ((k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ))*
      (4*(X:ℝ)/(R:ℝ)+16*Real.sqrt (bf Q)*(X:ℝ)/Real.sqrt (T+1:ℕ)+
        4*(Q:ℝ)*bf Q*Real.sqrt X)
lemma b2p (Q X T R k : ℕ) :
    0≤be Q X T R k:=by
  have hs:=b00 Q X T
  have hh:=(b0q Q).le
  have hl:=bA (X+1)
  unfold be
  positivity
lemma b2Q (Q X T D : ℕ) (hD : 1≤D) (hQ : 2*D≤Q) :
    bF (2*D) X T≤(D:ℝ)*
      (4*(X:ℝ)/(D:ℝ)+16*Real.sqrt (bf Q)*(X:ℝ)/Real.sqrt (T+1:ℕ)+
        4*(Q:ℝ)*bf Q*Real.sqrt X):=by
  let H:=bf Q
  have hH : 0≤H:=(b0q Q).le
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hQr : 2*(D:ℝ) ≤ Q := by exact_mod_cast hQ
  have hz : ((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H :=
    z0 (b4H hQ) (sq_nonneg _)
  have hs : Real.sqrt (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
      ((2*D:ℕ):ℝ)*Real.sqrt H:=by
    apply (Real.sqrt_le_sqrt hz).trans_eq
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (z6 _)]
  have htail : (((2*D:ℕ):ℝ)^2*H)*(2*Real.sqrt X) ≤
      (D:ℝ)*(4*(Q:ℝ)*H*Real.sqrt X):=by
    calc
      _ = (2*(D:ℝ))*(4*(D:ℝ)*H*Real.sqrt X) := by push_cast; ring
      _≤(Q:ℝ)*(4*(D:ℝ)*H*Real.sqrt X) :=
        z1 hQr (by positivity)
      _ = _ := by ring
  unfold bF
  calc
    _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*Real.sqrt H)*(8*(X:ℝ)/Real.sqrt (T+1:ℕ))+
        ((((2*D:ℕ):ℝ)^2*H)*(2*Real.sqrt X)) :=
      add_le_add (add_le_add le_rfl (z1 hs (by positivity)))
        (z1 hz (by positivity))
    _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*Real.sqrt H)*(8*(X:ℝ)/Real.sqrt (T+1:ℕ))+
        (D:ℝ)*(4*(Q:ℝ)*H*Real.sqrt X):=add_le_add le_rfl htail
    _=_:=by
      change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*Real.sqrt H*(X:ℝ)/Real.sqrt (T+1:ℕ)+
        4*(Q:ℝ)*H*Real.sqrt X)
      push_cast
      field_simp
      ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma b3i (Q X T k D : ℕ) (hD : 1≤D)
    (hQ : 2*D≤Q) (hk : X+1≤2^k) :
    (∑ d∈Finset.Ioc D (2*D),bd (X:ℝ) d/(d.totient:ℝ)) ≤
      be Q X T D k:=by
  have hDr : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hdq : ((2*D:ℕ):ℝ) ≤ Q := by exact_mod_cast hQ
  have hsq : (((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by
    nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from z6 _]
  have hshort : (((2*D:ℕ):ℝ)^2)*bi (2*D) X T ≤
      (D:ℝ)*(2*(Q:ℝ)*bi Q X T):=by
    calc
      _≤(((2*D:ℕ):ℝ)^2)*bi Q X T :=
        z0 (b4n hQ X T) (sq_nonneg _)
      _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*bi Q X T :=
        z1 hsq (b00 _ _ _)
      _ = _ := by push_cast; ring
  have hbilin:=b2Q Q X T D hD hQ
  have hC : 0≤(k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ):=by
    have h:=bA (X+1)
    positivity
  have h:=(b1D (2*D) X T k D hD hk).trans
    (add_le_add hshort (by
      convert z0 hbilin hC using 1
      ring))
  apply (mul_le_mul_iff_right₀ hDr).mp
  convert h using 1
  unfold be
  ring
lemma b14 (Q X T k : ℕ) {R D : ℕ}
    (hR : 1≤R) (hRD : R≤D) :
    be Q X T D k≤be Q X T R k:=by
  have hdiv : 4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ) :=
    ze (by positivity) (by exact_mod_cast (show 0 < R by omega))
      (by exact_mod_cast hRD)
  have hC : 0≤(k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ):=by
    have h:=bA (X+1)
    positivity
  unfold be
  exact add_le_add le_rfl (z0
    (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma b5t {A : Type*} [AddCommMonoid A] (F : ℕ→A) (r n : ℕ) :
    (∑ d∈Finset.Ioc (2^r) (2^(r+n)),F d)=
      ∑ j∈Finset.range n,∑ d∈Finset.Ioc (2^(r+j)) (2^(r+j+1)),F d:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
      pow_le_pow_right₀ (by omega) (by omega))
      (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma b4g (X T k r n : ℕ) (hk : X+1≤2^k) :
    (∑ d∈Finset.Ioc (2^r) (2^(r+n)),bd (X:ℝ) d/(d.totient:ℝ)) ≤
      (n:ℝ)*be (2^(r+n)) X T (2^r) k:=by
  rw [b5t]
  calc
    _≤∑ _j∈Finset.range n,be (2^(r+n)) X T (2^r) k:=by
      apply z5
      intro j hj
      have hjn:=zc.mp hj
      have hD : 1 ≤ 2^(r+j) := one_le_pow₀ (by omega)
      have hpow : 2^(r+j+1)=2*2^(r+j) := by rw [pow_succ]; omega
      rw [hpow]
      apply (b3i (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
      · exact b14 _ _ _ _ (one_le_pow₀ (by omega))
          (pow_le_pow_right₀ (by omega) (by omega))
      · rw [←hpow]
        exact pow_le_pow_right₀ (by omega) (by omega)
    _ = _ := by simp
lemma b0T (X T k r n : ℕ) (hk : X+1≤2^k) :
    (∑ q∈Finset.Icc 1 (2^(r+n)),(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈Finset.Icc 1 (2^r),bd (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*be (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*Real.log (2^(r+n):ℕ):=by
  have hR : 2^r ≤ 2^(r+n) := pow_le_pow_right₀ (by omega) (by omega)
  have hRpos : 1 ≤ 2^r := one_le_pow₀ (by omega)
  have he : Finset.Icc 1 (2^(r+n))=Finset.Icc 1 (2^r)∪Finset.Ioc (2^r) (2^(r+n)):=by
    ext d
    simp only [z9,Finset.mem_union,zb]
    omega
  have hd : Disjoint (Finset.Icc 1 (2^r)) (Finset.Ioc (2^r) (2^(r+n))):=by
    apply Finset.disjoint_left.mpr
    intro d h1 h2
    have h1':=z9.mp h1
    have h2':=zb.mp h2
    omega
  have h:=b0R (X:ℝ) (2^(r+n))
  simp only [Nat.floor_natCast] at h
  apply h.trans
  rw [he,Finset.sum_union hd]
  exact add_le_add (z1
    (add_le_add le_rfl (b4g X T k r n hk)) (sq_nonneg _)) le_rfl
lemma b0x (X T k r n Q : ℕ)
    (hk : X+1≤2^k) (hQ : Q≤2^(r+n)) :
    (∑ q∈Finset.Icc 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      ((∑ d∈Finset.Icc 1 (2^r),bd (X:ℝ) d/(d.totient:ℝ))+
        (n:ℝ)*be (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
      ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*Real.log (2^(r+n):ℕ):=by
  apply le_trans ?_ (b0T X T k r n hk)
  apply z2
  · intro q hq
    have h:=z9.mp hq
    exact z9.mpr ⟨h.1,h.2.trans hQ⟩
  · intro q _ _
    exact NNReal.coe_nonneg _
lemma b4o (x : ℝ) (q : ℕ) :
    (endpointError x q:ℝ)≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+
      |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
  have hb : 0≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
    positivity
  change (endpointError x q:ℝ) ≤
    ((⟨(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro c hc
  split_ifs with hcop
  · apply NNReal.coe_le_coe.mp
    change |residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-x/q.totient|≤_
    calc
      _≤|residuePrefix ArithmeticFunction.vonMangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
          |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=abs_sub_le _ _ _
      _≤(endpointError (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
        apply add_le_add (b4A ⌊x⌋₊ (zc.mp hc) hcop)
        rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤q.totient from z6 _),abs_sub_comm]
  · exact bot_le
lemma b3u (x : ℝ) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈Finset.Icc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+
        |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
  apply (z5 (fun q _ => b4o x q)).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  calc
    _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈Finset.Icc 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
      rw [Finset.mul_sum]
      apply z4 rfl
      intro q _
      ring
    _≤_:=z0 (b1l Q) (abs_nonneg _)
lemma b15 {x : ℝ} (hx : 0≤x) (Q : ℕ) :
    (∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ)) ≤
      (∑ q∈Finset.Icc 1 Q,(endpointError (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
  apply (b3u x Q).trans
  apply add_le_add le_rfl
  have h1 : 0≤x-(⌊x⌋₊:ℝ):=sub_nonneg.mpr (Nat.floor_le hx)
  have h2 : |x-(⌊x⌋₊:ℝ)|≤1:=by
    rw [abs_of_nonneg h1]
    have h:=Nat.lt_floor_add_one x
    linarith
  simpa only [one_mul] using z1 h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def b5c : Prop :=
  ∀ A B : ℝ,0<A→0<B→∃ M : ℝ,0<M∧∃ x₀ : ℝ,1<x₀ ∧
    ∀ x : ℝ,x₀≤x→∀ d : ℕ,0<d→(d:ℝ)≤(Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d,χ.IsPrimitive →
        ‖b5 x χ‖≤M*x*(Real.log x)^(-A)
lemma b3O {x M : ℝ} (hM : 0≤M) {d : ℕ} (hd : 0<d)
    (h : ∀ χ : DirichletCharacter ℂ d,χ.IsPrimitive→‖b5 x χ‖≤M) :
    bd x d/(d.totient:ℝ)≤M:=by
  classical
  let : NeZero d := ⟨by omega⟩
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcard : Fintype.card (DirichletCharacter ℂ d)=d.totient:=by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  apply (div_le_iff₀ hphi).mpr
  calc
    _≤∑ _χ∈(Finset.univ : Finset (DirichletCharacter ℂ d)).filter
        DirichletCharacter.IsPrimitive,M:=by
      exact z5 (fun χ hχ => h χ (z8.mp hχ).2)
    _≤∑ _χ : DirichletCharacter ℂ d,M :=
      z2 (Finset.filter_subset _ _) (fun _ _ _ => hM)
    _ = _ := by simp [hcard, mul_comm]
lemma b4h {x M : ℝ} (hM : 0≤M) (R : ℕ)
    (h : ∀ d : ℕ,0<d→d≤R→∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive→‖b5 x χ‖≤M) :
    (∑ d∈Finset.Icc 1 R,bd x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
  calc
    _≤∑ _d∈Finset.Icc 1 R,M:=by
      apply z5
      intro d hd
      obtain ⟨hd0,hdR⟩:=z9.mp hd
      exact b3O hM (by omega) (h d (by omega) hdR)
    _ = _ := by simp
noncomputable def bK (x : ℝ) : ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma b3e : Monotone bK:=by
  intro x y hxy
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.floor_mono hxy)) 1
lemma b1K {x : ℝ} (hx : 1≤x) :
    x<((2^(bK x):ℕ):ℝ)∧((2^(bK x):ℕ):ℝ)≤2*x:=by
  have hf : 0<⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊x⌋₊
  have hup := Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0)
  constructor
  · apply (Nat.lt_floor_add_one x).trans_le
    exact_mod_cast hlo
  · unfold bK
    rw [pow_succ]
    push_cast
    have hh : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤x :=
      (by exact_mod_cast hup : ((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
        (Nat.floor_le (by linarith))
    push_cast at hh
    nlinarith
lemma b0u {X : ℕ} (hX : 2≤X) :
    Real.log (X+1:ℕ)≤2*Real.log (X:ℝ):=by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ ≤ Real.log ((X:ℝ)^2) := Real.log_le_log (by positivity) (by push_cast; nlinarith)
    _ = _ := by rw [Real.log_pow]; ring
lemma b0M {X : ℕ} (hX : 2≤X) (hL : 1≤Real.log (X:ℝ)) :
    X+1≤2^(bK (X+1:ℕ)) ∧
      (bK (X+1:ℕ):ℝ)≤6*Real.log (X:ℝ):=by
  constructor
  · exact_mod_cast (b1K (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega : 1 ≤ X+1))).1.le
  · rw [bK,Nat.floor_natCast]
    push_cast
    have hn:=Real.natLog_le_logb (X+1) 2
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hd : Real.log (X+1:ℕ)/Real.log 2≤4*Real.log (X:ℝ):=by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h:=b0u hX
      nlinarith
    norm_num only [Real.logb,Nat.cast_ofNat] at hn
    linarith
lemma b3v {Q X T : ℕ} (hX : 2≤X)
    (hL : 1≤Real.log (X:ℝ)) (hQX : Q≤X)
    (hQ : (Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
    (hT : (T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
    bi Q X T≤32*(X:ℝ)^(3/8:ℝ)*(Real.log (X:ℝ))^2:=by
  let x : ℝ:=X
  let L : ℝ:=Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0<x:=lt_of_lt_of_le zero_lt_one hx1
  have hL0 : 0 ≤ L := by dsimp [L,x]; linarith
  have htX : (T:ℝ)≤x:=hT.trans (by
    simpa only [Real.rpow_one] using z3 hx1
      (by norm_num : (1/16:ℝ) ≤ 1))
  have htL : Real.log (T:ℝ) ≤ L := bl (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
  have hqL : Real.log (Q:ℝ)≤L:=bl hQX
  have hxxL : Real.log (X+1:ℕ)≤2*L:=b0u hX
  have hqroot : Real.sqrt Q≤2*x^(1/4:ℝ):=by
    apply (Real.sqrt_le_sqrt hQ).trans_eq
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow,←Real.rpow_mul hx.le]
    norm_num
  have hK : Real.sqrt Q*(1+Real.log Q)≤4*x^(1/4:ℝ)*L:=by
    calc
      _ ≤ (2*x^(1/4:ℝ))*(2*L) := mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
        (by have hh:=bA Q; linarith) (by positivity)
      _ = _ := by ring
  have ht2 : ((T*T:ℕ):ℝ)≤x^(1/8:ℝ):=by
    calc
      _ = (T:ℝ)^2 := by push_cast; ring
      _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (z6 T) hT 2
      _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]; norm_num
  have httL : Real.log (T*T:ℕ)≤2*L:=by
    calc
      _ = 2*Real.log (T:ℝ) := by rw [Nat.cast_mul, ←pow_two,Real.log_pow]; norm_num
      _ ≤ _ := by linarith
  have he1 : x^(1/16:ℝ)≤x^(3/8:ℝ) :=
    z3 hx1 (by norm_num)
  have he2 : x^(5/16:ℝ)≤x^(3/8:ℝ) :=
    z3 hx1 (by norm_num)
  have h1 : (T:ℝ)*Real.log T≤x^(3/8:ℝ)*L^2:=by
    calc
      _ ≤ x^(3/8:ℝ)*L := mul_le_mul (hT.trans he1) htL (bA _) (by positivity)
      _ ≤ _ := z0 (by dsimp [L,x] at *; nlinarith) (by positivity)
  have h2 : (T:ℝ)*(2*Real.log (X+1:ℕ)*(Real.sqrt Q*(1+Real.log Q))) ≤
      16*x^(3/8:ℝ)*L^2:=by
    calc
      _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)) := by gcongr
      _=16*x^(5/16:ℝ)*L^2:=by
        rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Real.rpow_add hx]; ring
      _ ≤ _ := by gcongr
  have h3 : (((T*T:ℕ):ℝ)*Real.log (T*T:ℕ))*(Real.sqrt Q*(1+Real.log Q)) ≤
      8*x^(3/8:ℝ)*L^2:=by
    calc
      _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L) := by gcongr
      _ = _ := by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Real.rpow_add hx]; ring
  unfold bi
  dsimp only
  change _≤32*x^(3/8:ℝ)*L^2
  nlinarith [mul_nonneg (zg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma b1n {Q X : ℕ} (hQ : Q≤X)
    (hL : 1≤Real.log (X:ℝ)) :
    bf Q≤3*Real.log (X:ℝ):=by
  unfold bf
  rw [Nat.cast_pow,Real.log_pow]
  have h:=bl hQ
  norm_num only [Nat.cast_ofNat]
  linarith
lemma b2q {Q X : ℕ} (hQ : Q≤X)
    (hL : 1≤Real.log (X:ℝ)) :
    Real.sqrt (bf Q)≤2*Real.log (X:ℝ):=by
  apply (Real.sqrt_le_sqrt (b1n hQ hL)).trans
  apply (Real.sqrt_le_left (by linarith)).mpr
  nlinarith
lemma b5q {x L a b c : ℝ} (hx : 0<x) (hL : 0<L)
    (h : L^a≤x^b) : x^(1-b)*L^c≤x*L^(c-a):=by
  calc
    _=(x^(1-b)*L^(c-a))*L^a:=by
      rw [mul_assoc,←Real.rpow_add hL,sub_add_cancel]
    _≤(x^(1-b)*L^(c-a))*x^b :=
      z0 h (by positivity)
    _=_:=by
      rw [mul_right_comm,←Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
lemma b0h {x L a b a' b' c : ℝ}
    (hx : 1≤x) (hL : 1≤L) (h : L^a≤x^b) (ha : a'≤a) (hb : b≤b') :
    x^(1-b')*L^c≤x*L^(c-a') :=
  b5q (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
    ((z3 hL ha).trans
      (h.trans (z3 hx hb)))
lemma b10 (a : ℝ) {s : ℝ} (hs : 0<s) :
    ∀ᶠ x : ℝ in atTop,(Real.log x)^a≤x^s:=by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℝ)] with x h hx
  simpa only [Real.norm_eq_abs,abs_of_nonneg (zg (Real.log_nonneg hx) _),
    abs_of_nonneg (zg (by linarith : 0≤x) _),one_mul] using h
lemma b2r {Q X T R k : ℕ} {A : ℝ}
    (hA : 0<A) (hX : 2≤X) (hL : 1≤Real.log (X:ℝ)) (hQX : Q≤X)
    (hQ : (Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10))
    (hR : (Real.log (X:ℝ))^(A+10)≤(R:ℝ))
    (hk : (k:ℝ)≤6*Real.log (X:ℝ))
    (hT : (T:ℝ)≤(X:ℝ)^(1/16:ℝ))
    (hTroot : (X:ℝ)^(1/32:ℝ)≤Real.sqrt (T+1:ℕ))
    (hpower : (Real.log (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
    be Q X T R k ≤
      8000*(X:ℝ)*(Real.log (X:ℝ))^(-A-3):=by
  let x : ℝ:=X
  let L : ℝ:=Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0<x:=lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1≤L:=hL
  have hL0 : 0<L:=lt_of_lt_of_le zero_lt_one hL1
  have hneg : L^(-A-10)≤1:=by
    simpa only [Real.rpow_zero] using z3 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQweak : (Q:ℝ)≤4*x^(1/2:ℝ):=by
    apply hQ.trans
    exact (z0 hneg (by positivity)).trans_eq (mul_one _)
  have hsnonneg:=b00 Q X T
  have hHnonneg:=(b0q Q).le
  have hshort:=b3v hX hL hQX hQweak hT
  have hshortAbs : x^(7/8:ℝ)*L^2≤x*L^(-A-3):=by
    convert b0h (c:=2) hx1 hL1 hpower
      (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hshortTotal : 2*(Q:ℝ)*bi Q X T≤256*x*L^(-A-3):=by
    calc
      _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2) := by gcongr
      _=256*(x^(7/8:ℝ)*L^2):=by
        rw [show (7/8:ℝ)=1/2+3/8 by norm_num, Real.rpow_add hx]; ring
      _ ≤ _ := by nlinarith [hshortAbs]
  have hcoef : (k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ)≤84*L^3:=by
    calc
      _≤(6*L)*(7*L)*(2*L):=by
        gcongr
        · dsimp [L,x] at *;linarith
        · exact b0u hX
      _ = _ := by ring
  have hRpos : 0<(R:ℝ):=(Real.rpow_pos_of_pos hL0 _).trans_le hR
  have hb1 : 4*x/(R:ℝ)≤4*x*L^(-A-6):=by
    calc
      _ ≤ 4*x/L^(A+10) := ze (by positivity)
        (Real.rpow_pos_of_pos hL0 _) hR
      _=4*x*L^(-A-10):=by
        rw [show -A-10=-(A+10) by ring,Real.rpow_neg hL0.le,div_eq_mul_inv]
      _≤_:=z0
        (z3 hL1 (by linarith)) (by positivity)
  have habs2 : x^(31/32:ℝ)*L≤x*L^(-A-6):=by
    convert b0h (c:=1) hx1 hL1 hpower
      (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
    all_goals ring_nf
    all_goals simp
  have hb2 : 16*Real.sqrt (bf Q)*x/Real.sqrt (T+1:ℕ) ≤
      32*x*L^(-A-6):=by
    calc
      _≤16*(2*L)*x/x^(1/32:ℝ):=by
        apply div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hx _) hTroot
        gcongr
        exact b2q hQX hL
      _=32*(x^(31/32:ℝ)*L):=by
        rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,Real.rpow_one]
        ring
      _ ≤ _ := by nlinarith [habs2]
  have hb3 : 4*(Q:ℝ)*bf Q*Real.sqrt X≤48*x*L^(-A-6):=by
    calc
      _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
        rw [Real.sqrt_eq_rpow]
        gcongr
        exact b1n hQX hL
      _=48*x*L^(-A-9):=by
        rw [show -A-9=(-A-10)+1 by ring,Real.rpow_add hL0,Real.rpow_one]
        have hh : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by rw [←Real.rpow_add hx]; norm_num
        calc
          _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L) := by ring
          _ = _ := by rw [hh]
      _≤_:=z0
        (z3 hL1 (by linarith)) (by positivity)
  have hbracket:=add_le_add (add_le_add hb1 hb2) hb3
  have hlarge : ((k:ℝ)*((k:ℝ)+1)*Real.log (X+1:ℕ))*
      (4*x/(R:ℝ)+16*Real.sqrt (bf Q)*x/Real.sqrt (T+1:ℕ)+
        4*(Q:ℝ)*bf Q*Real.sqrt X)≤7056*x*L^(-A-3):=by
    calc
      _≤(84*L^3)*(84*x*L^(-A-6)):=by
        apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
      _=_:=by
        rw [show -A-3=(-A-6)+3 by ring,Real.rpow_add hL0]
        norm_num
        ring
  unfold be
  change _≤8000*x*L^(-A-3)
  nlinarith [mul_pos hx (Real.rpow_pos_of_pos hL0 (-A-3))]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
lemma b2R {A : ℝ} (hA : 0<A) {X : ℕ}
    (hX : 16≤X) (hL : 2≤Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
    ∃ T k r n : ℕ,
      X+1≤2^k ∧
      2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
      2^(r+n)≤X ∧
      ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10) ∧
      (Real.log (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
      ((2^r:ℕ):ℝ)≤2*(Real.log (X:ℝ))^(A+10) ∧
      (n:ℝ)≤6*Real.log (X:ℝ) ∧
      (k:ℝ)≤6*Real.log (X:ℝ) ∧
      (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
      (X:ℝ)^(1/32:ℝ)≤Real.sqrt (T+1:ℕ):=by
  let x : ℝ:=X
  let L : ℝ:=Real.log x
  let B : ℝ:=A+10
  let y : ℝ:=2*x^(1/2:ℝ)*L^(-B)
  let T : ℕ:=⌊x^(1/16:ℝ)⌋₊
  let k : ℕ:=bK (X+1:ℕ)
  let r : ℕ:=bK (L^B)
  let m : ℕ:=bK y
  have hx16 : (16:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0 < L := by linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hLB : 1≤L^B:=Real.one_le_rpow hL1 hB.le
  have hneg : L^(-B)≤1:=by
    simpa only [Real.rpow_zero] using z3 hL1 (neg_nonpos.mpr hB.le)
  have hLL : L^B*L^B≤x^(1/2:ℝ):=by
    calc
      _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ) := mul_le_mul hpower hpower (by positivity) (by positivity)
      _ = x^(1/16:ℝ) := by rw [←Real.rpow_add hx]; norm_num
      _ ≤ _ := z3 hx1 (by norm_num)
  have heB : -B = -A-10 := by dsimp [B]; ring
  have hyeq : y=2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10):=by
    simp only [y,heB,L,x]
  have hLy : L^B≤y:=by
    have he : L^B*L^(-B)=1 := by rw [←Real.rpow_add hL0]; simp
    calc
      _ = (L^B*L^B)*L^(-B) := by rw [mul_assoc,he,mul_one]
      _ ≤ x^(1/2:ℝ)*L^(-B) := z1 hLL (by positivity)
      _ ≤ y := by dsimp [y]; nlinarith [mul_nonneg (zg hx.le (1/2:ℝ)) (zg hL0.le (-B))]
  have hy1 : 1≤y:=hLB.trans hLy
  have hry : r≤m:=b3e hLy
  have hrbounds:=b1K hLB
  have hmbounds:=b1K hy1
  have hsqrt : 4*x^(1/2:ℝ)≤x:=by
    rw [←Real.sqrt_eq_rpow]
    have hs : Real.sqrt x≤x/4:=by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith
    linarith
  have hymX : 2*y≤x:=by
    calc
      _ = 4*x^(1/2:ℝ)*L^(-B) := by dsimp [y]; ring
      _ ≤ 4*x^(1/2:ℝ) := (z0 hneg (by positivity)).trans_eq (mul_one _)
      _≤_:=hsqrt
  have hmX : 2^m≤X:=by
    have hh : ((2^m:ℕ):ℝ)≤(X:ℝ):=hmbounds.2.trans hymX
    exact_mod_cast hh
  have hymk : y≤(X+1:ℕ):=by
    have hy0 : 0 ≤ y := by positivity
    have hyx : y ≤ x := by linarith
    push_cast
    change y≤x+1
    linarith
  have hmk : m≤k:=b3e hymk
  have hkbounds := b0M (show 2 ≤ X by omega) (show 1 ≤ Real.log (X:ℝ) by linarith)
  have hrnm : r+(m-r)=m:=Nat.add_sub_of_le hry
  refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
  · rw [hrnm,←hyeq]
    exact hmbounds.1.le
  · simpa only [hrnm] using hmX
  · rw [hrnm]
    calc
      _≤2*y:=hmbounds.2
      _ = _ := by rw [hyeq]; ring
  · exact hrbounds.1.le
  · exact hrbounds.2
  · exact (by exact_mod_cast (Nat.sub_le m r).trans hmk : ((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
  · exact Nat.floor_le (zg hx.le _)
  · have ht:=(Nat.lt_floor_add_one (x^(1/16:ℝ))).le
    have hh:=Real.sqrt_le_sqrt ht
    change Real.sqrt (x^(1/16:ℝ))≤Real.sqrt ((T:ℝ)+1) at hh
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hx.le] at hh
    norm_num at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh
lemma b2S {A M : ℝ} (hA : 0<A) (hM : 0≤M)
    {X Q : ℕ} (hX : 16≤X) (hL : 2≤Real.log (X:ℝ))
    (hpower : (Real.log (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
    (hQ : (Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(Real.log (X:ℝ))^(-A-10))
    (hsmall : ∀ d : ℕ,0<d→(d:ℝ)≤(Real.log (X:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d,χ.IsPrimitive →
        ‖b5 (X:ℝ) χ‖≤M*(X:ℝ)*(Real.log (X:ℝ))^(-2*A-14)) :
    (∑ q∈Finset.Icc 1 Q,(endpointError (X:ℝ) q:ℝ)) ≤
      (8*M+192024)*(X:ℝ)*(Real.log (X:ℝ))^(-A):=by
  obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
    b2R hA hX hL hpower
  let P : ℕ:=2^(r+n)
  let R : ℕ:=2^r
  let x : ℝ:=X
  let L : ℝ:=Real.log x
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0<x:=lt_of_lt_of_le zero_lt_one hx1
  have hL1 : 1 ≤ L := by dsimp [L,x]; linarith
  have hL0 : 0<L:=lt_of_lt_of_le zero_lt_one hL1
  have hQP : Q≤P:=by
    change Q≤2^(r+n)
    exact_mod_cast hQ.trans hcover
  have hH : (harmonic P:ℝ)≤2*L:=b2f hPX hL1
  have hH2 : (harmonic P:ℝ)^2 ≤ 4*L^2 := by nlinarith [b0d P]
  have hsmallR : (∑ d∈Finset.Icc 1 R,bd x d/(d.totient:ℝ)) ≤
      (R:ℝ)*(M*x*L^(-2*A-14)):=by
    apply b4h (by positivity)
    intro d hd hdR χ hχ
    apply hsmall d hd ?_ χ hχ
    calc
      (d:ℝ) ≤ R := by exact_mod_cast hdR
      _≤2*L^(A+10):=hRhi
      _ ≤ L*L^(A+10) := z1 hL (by positivity)
      _ = L^(A+11) := by rw [show A+11=1+(A+10) by ring,Real.rpow_add hL0 1 (A+10),Real.rpow_one]
  have hsmallTotal : (∑ d∈Finset.Icc 1 R,bd x d/(d.totient:ℝ)) *
      (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
    calc
      _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
        apply mul_le_mul (hsmallR.trans (z1 hRhi (by positivity))) hH2
          (sq_nonneg _) (by positivity)
      _=8*M*x*L^(-A-2):=by
        conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
          Real.rpow_add hL0,Real.rpow_add hL0,Real.rpow_two]
        ring
      _≤_:=z0
        (z3 hL1 (by linarith)) (by positivity)
  have hhi := b2r hA (show 2 ≤ X by omega) hL1 hPX
    hP hRlo hkL hT hTroot hpower
  have hhighTotal : ((n:ℝ)*be P X T R k)*(harmonic P:ℝ)^2 ≤
      192000*x*L^(-A):=by
    calc
      _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
        apply mul_le_mul (mul_le_mul hn hhi (b2p _ _ _ _ _) (by positivity))
          hH2 (sq_nonneg _) (by positivity)
      _=_:=by
        conv_rhs => rw [show -A=(-A-3)+1+2 by ring,Real.rpow_add hL0,Real.rpow_add hL0,
          Real.rpow_one,Real.rpow_two]
        ring
  have hlog2 : (Nat.log 2 X:ℝ)≤6*L:=by
    have hmono : Nat.log 2 X≤bK (X+1:ℕ):=by
      unfold bK
      rw [Nat.floor_natCast]
      exact (Nat.log_mono_right (Nat.le_succ X)).trans (Nat.le_succ _)
    exact (by exact_mod_cast hmono : (Nat.log 2 X:ℝ) ≤ (bK (X+1:ℕ):ℝ)).trans
      (b0M (show 2 ≤ X by omega) hL1).2
  have hlogP : Real.log (P:ℝ)≤L:=bl hPX
  have hcost : (P:ℝ)*(Nat.log 2 X:ℝ)*Real.log P≤24*x*L^(-A):=by
    calc
      _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by
        gcongr
      _=24*x^(1/2:ℝ)*L^(-A-8):=by
        rw [show -A-8=(-A-10)+1+1 by ring,Real.rpow_add hL0,Real.rpow_add hL0,Real.rpow_one]
        ring
      _≤_:=by
        have hsx : x^(1/2:ℝ)≤x:=by
          simpa only [Real.rpow_one] using (z3 hx1
            (by norm_num : (1/2:ℝ) ≤ 1))
        apply mul_le_mul (z0 hsx (by norm_num : (0:ℝ) ≤ 24))
          (z3 hL1 (by linarith)) (by positivity) (by positivity)
  have hfinite:=b0x X T k r n Q hk hQP
  apply hfinite.trans
  change ((∑ d∈Finset.Icc 1 R,bd x d/(d.totient:ℝ))+
    (n:ℝ)*be P X T R k)*(harmonic P:ℝ)^2+
      (P:ℝ)*(Nat.log 2 X:ℝ)*Real.log P≤(8*M+192024)*x*L^(-A)
  rw [add_mul]
  nlinarith [hsmallTotal,hhighTotal,hcost]
lemma b2s {A M x : ℝ} (hA : 0<A) (hM : 0≤M)
    (hx : 0≤x) (hX : 16≤⌊x⌋₊) (hL : 2≤Real.log (⌊x⌋₊:ℝ))
    (hpower : (Real.log (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
    (hsmall : ∀ d : ℕ,0<d→(d:ℝ)≤(Real.log (⌊x⌋₊:ℝ))^(A+11) →
      ∀ χ : DirichletCharacter ℂ d,χ.IsPrimitive →
        ‖b5 (⌊x⌋₊:ℝ) χ‖≤M*(⌊x⌋₊:ℝ)*(Real.log (⌊x⌋₊:ℝ))^(-2*A-14)) :
    (∑ q∈Finset.Icc 1 ⌊x^(1/2:ℝ)*(Real.log x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
      ((8*M+192028)*(2:ℝ)^A)*x*(Real.log x)^(-A):=by
  let X : ℕ:=⌊x⌋₊
  let Q : ℕ:=⌊x^(1/2:ℝ)*(Real.log x)^(-(A+10))⌋₊
  let L : ℝ:=Real.log (X:ℝ)
  have hX16 : (16:ℝ)≤X:=by
    change (16:ℝ)≤(⌊x⌋₊:ℝ)
    exact_mod_cast hX
  have hX1 : (1:ℝ) ≤ X := by linarith
  have hX0 : (0:ℝ) < X := by linarith
  have hfloor : (X:ℝ)≤x:=Nat.floor_le hx
  have hceil : x<(X:ℝ)+1:=Nat.lt_floor_add_one x
  have hL1 : 1 ≤ L := by dsimp [L,X]; linarith
  have hL0 : 0 < L := by linarith
  have hloglo : L≤Real.log x:=Real.log_le_log hX0 hfloor
  have hlogx0 : 0<Real.log x:=hL0.trans_le hloglo
  have hloghi : Real.log x≤2*L :=
    calc
      _ ≤ Real.log (X+1:ℕ) := Real.log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
      _ ≤ _ := b0u (by omega)
  have hroot : x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt (4*(X:ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  have hQ : (Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
    calc
      _ ≤ x^(1/2:ℝ)*(Real.log x)^(-(A+10)) := Nat.floor_le (by positivity)
      _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=mul_le_mul hroot
        (Real.rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
      _ = _ := by congr 1; congr 1; ring
  have hneg : L^(-A-10)≤1:=by
    simpa only [Real.rpow_zero] using z3 hL1
      (show -A-10 ≤ 0 by linarith)
  have hQX : Q≤X:=by
    have hrootsmall : 2*(X:ℝ)^(1/2:ℝ)≤X:=by
      rw [←Real.sqrt_eq_rpow]
      have hs : Real.sqrt (X:ℝ)≤(X:ℝ)/2:=by
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith
      linarith
    have hh₁ : 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
      simpa only [mul_one] using z0 hneg
        (by positivity : 0 ≤ 2*(X:ℝ)^(1/2:ℝ))
    have hh : (Q:ℝ)≤X:=hQ.trans (hh₁.trans hrootsmall)
    exact_mod_cast hh
  have hnat:=b2S hA hM hX hL hpower hQ hsmall
  have hH : (harmonic Q:ℝ)≤2*L:=b2f hQX hL1
  have habs : L^2≤(X:ℝ)*L^(-A):=by
    convert b0h (c:=2) hX1 hL1 hpower
      (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have htotal : (∑ q∈Finset.Icc 1 Q,(endpointError x q:ℝ)) ≤
      (8*M+192028)*(X:ℝ)*L^(-A):=by
    have hh:=b15 hx Q
    have hH2 : (harmonic Q:ℝ)^2 ≤ 4*L^2 := by nlinarith [b0d Q]
    nlinarith [hnat,hh,habs,hH2]
  have hlogscale : L^(-A)≤(2:ℝ)^A*(Real.log x)^(-A):=by
    calc
      _ ≤ (Real.log x/2)^(-A) := Real.rpow_le_rpow_of_nonpos (by linarith)
        (by linarith) (by linarith)
      _=_:=by
        rw [Real.div_rpow (by linarith : 0 ≤ Real.log x) (by norm_num : (0:ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
        ring
  apply htotal.trans
  calc
    _ ≤ (8*M+192028)*x*((2:ℝ)^A*(Real.log x)^(-A)) := by gcongr
    _ = _ := by ring
lemma b1E (hs : b5c) : BombieriVinogradov:=by
  intro A hA
  obtain ⟨M,hM,x₀,hx₀,hSW⟩ := hs (2*A+14) (A+11) (by linarith) (by linarith)
  refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
  have hf : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (∑ q∈Finset.Icc 1 ⌊x^(1/2:ℝ)*(Real.log x)^(-(A+10))⌋₊,(endpointError x q:ℝ)) ≤
        ((8*M+192028)*(2:ℝ)^A)*x*(Real.log x)^(-A):=by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
      (Real.tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
      hf.eventually_ge_atTop x₀,
      hf.eventually (b10 (A+10) (by norm_num : (0:ℝ)<1/32))]
      with x hx hX hL hxsw hp
    apply b2s hA hM.le hx hX hL hp
    intro d hd hdL χ hχ
    convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
    congr 1
    congr 1
    ring
  obtain ⟨z,hz⟩:=eventually_atTop.mp he
  refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
  intro x hx
  exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
noncomputable def b9 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ→ℂ :=
  if χ=1 then DirichletCharacter.LFunctionTrivChar₁ q else χ.LFunction
noncomputable def bO {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (b9 χ) s / b9 χ s
lemma b0m {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Differentiable ℂ (b9 χ):=by
  unfold b9
  split_ifs with hχ
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · exact DirichletCharacter.differentiable_LFunction hχ
lemma b1c {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1≤s.re) :
    b9 χ s ≠ 0:=by
  unfold b9
  split_ifs with hχ
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma b1u {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : b9 χ s ≠ 0) :
    AnalyticAt ℂ (bO χ) s:=by
  have h:=(b0m χ).analyticAt s
  exact h.deriv.neg.div h hs
lemma b38 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    bO χ s =
      LSeries (fun n : ℕ => χ (n : ZMod q)*(ArithmeticFunction.vonMangoldt n : ℂ)) s -
        (if χ=1 then 1 / (s - 1) else 0):=by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  change LSeries (fun n : ℕ => χ (n : ZMod q)*(ArithmeticFunction.vonMangoldt n : ℂ)) s =
    -deriv (LSeries (fun n : ℕ => χ (n : ZMod q))) s /
      LSeries (fun n : ℕ => χ (n : ZMod q)) s at hL
  rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
  by_cases hχ : χ=1
  · subst χ
    have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
      (1 : DirichletCharacter ℂ q) (.inr hs1) hs.le
    simp only [bO,b9,↓reduceIte]
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
      DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1]
    change -((s-1)*deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) /
      ((s-1)*DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s)=_
    field_simp
    ring
  · simp [bO,b9,hχ]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def bs (A : ℝ→ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma b0r {A : ℝ→ℂ} {u D : ℝ} (hu : 0<u) (hD : 0≤D)
    (hA : Measurable A) (hbound : ∀ t,u<t→‖A t‖≤D) {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact z1 (hbound t ht) (norm_nonneg _)
lemma b1O {A : ℝ→ℂ} {u D : ℝ} (hu : 0<u) (_hD : 0≤D)
    (_hA : Measurable A) (hbound : ∀ t,u<t→‖A t‖≤D) {s : ℂ} (hs : 0<s.re) :
    ‖bs A u s‖≤D*u^(-s.re)/s.re:=by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact z1 (hbound t ht) (zg (hu.trans ht).le _)
    _=_:=by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf
lemma b3P {A : ℝ→ℂ} {u : ℝ} (hu : 0≤u) (s : ℂ) :
    bs A u s=mellin ((Ioi u).indicator A) (-s):=by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold bs
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma b21 {A : ℝ→ℂ} {u D : ℝ} (hu : 0<u) (hD : 0≤D)
    (hA : Measurable A) (hbound : ∀ t,u<t→‖A t‖≤D) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (bs A u) s:=by
  let B:=(Ioi u).indicator A
  have hm : Measurable B:=hA.indicator measurableSet_Ioi
  have hb : ∀ t,‖B t‖≤D:=by
    intro t
    by_cases ht : u<t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))):=by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))):=by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : bs A u=fun z => mellin B (-z):=funext (b3P hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg
open Finset
lemma b4S {f : ℕ→ℂ} {q : ℕ} (hq : 0<q)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤1) (N : ℕ) : ‖∑ n∈range N,f n‖≤q:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _≤∑ n∈range N,‖f n‖:=norm_sum_le _ _
        _≤∑ _n∈range N,(1:ℝ):=sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma b3f {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n∈range q,χ (n : ZMod q)=0:=by
  rw [←Fin.sum_univ_eq_sum_range]
  have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1),χ i)=0 at hz
    calc
      _=∑ i : Fin (q+1),χ (i : Fin (q+1)):=by
        apply z4 rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _=0:=hz
lemma b4T {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n∈Icc 1 N,χ (n : ZMod q)‖≤q+1:=by
  have hr:=b4S (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (b3f hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n∈range (N+1),χ (n : ZMod q) =
      χ (0 : ZMod q)+∑ n∈Icc 1 N,χ (n : ZMod q):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _≤‖χ (0 : ZMod q)+∑ n∈Icc 1 N,χ (n : ZMod q)‖+‖χ 0‖:=norm_sub_le _ _
    _≤q+1:=add_le_add hr (χ.norm_le_one _)
noncomputable def b2 (f : ℕ→ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n∈Icc 1 ⌊t⌋₊,f n) - c*t
lemma bD (f : ℕ→ℂ) (c : ℂ) :
    Measurable (b2 f c):=by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n∈Icc 1 N,f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)
noncomputable def bq (f : ℕ→ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*bs (b2 f c) 1 s
lemma b09 {f : ℕ→ℂ} {c : ℂ} {D : ℝ} (hD : 0≤D)
    (hb : ∀ t,1<t→‖b2 f c t‖≤D) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (bq f c) s:=by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (b21 zero_lt_one hD (bD f c) hb hs))
lemma b0i {f : ℕ→ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n,‖f n‖≤1) (hD : 0≤D)
    (hb : ∀ t,1<t→‖b2 f c t‖≤D) {s : ℂ} (hs : 1<s.re) :
    bq f c s=LSeries f s - c/(s-1):=by
  have hO : (fun n => ∑ k∈Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
    refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one,one_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _≤∑ _k∈Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA:=b0r zero_lt_one hD (bD f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1<t) :
      (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
      b2 f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [b2]
    rw [sub_mul,mul_assoc c,ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one,one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he,neg_div_neg_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi he,
    integral_add hiA (hi.const_mul c),integral_const_mul,hv]
  dsimp [bq,bs]
  field_simp [hs0]
  ring
lemma b4y {f : ℕ→ℂ} (hf : f 0=0) (N : ℕ) :
    ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:=by
  rw [←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
  simp [hf]
lemma b5h {f : ℕ→ℂ} (hf : f 0=0) {N : ℕ} (hN : 1≤N)
    {s : ℂ} (hs : 0<s.re) :
    ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
      (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
        s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : s ≠ 0:=Complex.ne_zero_of_re_pos hs
  have hd (t:ℝ) (ht : t∈Set.Icc 1 (N:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
    rw [show -(s+1) = -s-1 by ring]
    exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
    intro t ht
    exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
      (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
  have hi : IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  have ha := sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
  have he : (insert 1 (Finset.Ioc 1 N) : Finset ℕ)=Finset.Icc 1 N:=by
    ext k
    simp only [Finset.mem_insert,zb,z9]
    omega
  have hint : (∫ t in Set.Ioc (1:ℝ) (N:ℝ),
      deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
      (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
    rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,b4y hf]
    ring
  simp only [Nat.cast_one,Complex.ofReal_natCast,Complex.ofReal_one] at ha
  rw [hint] at ha
  simp only [one_cpow,one_mul,b4y hf,Finset.Icc_self,sum_singleton] at ha
  conv_lhs => rw [←he,sum_insert (by simp)]
  simp only [Nat.cast_one,one_cpow,mul_one]
  simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
  rw [ha]
  ring
lemma b22 {N : ℝ} (hN : 1≤N) (s : ℂ) :
    (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  by_cases hs : s=1
  · subst s
    simp
  · have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
    rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
    simp only [Complex.ofReal_one,one_cpow]
    have he : -s+1 = 1-s := by ring
    rw [he]
    field_simp
lemma b4U {f : ℕ→ℂ} {c : ℂ} {D : ℝ} (hf : f 0=0)
    (hD : 0≤D) (hb : ∀ t,1<t→‖b2 f c t‖≤D)
    {N : ℕ} (hN : 1≤N) {s : ℂ} (hs : 0<s.re) :
    bq f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
      b2 f c N*(N:ℂ)^(-s) +
      s*bs (b2 f c) N s -
      c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (N:ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hi:=b0r zero_lt_one hD (bD f c) hb hs
  have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hp : ∀ t∈Set.Icc (1:ℝ) (N:ℝ),
      (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
    intro t ht
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
    nth_rw 1 [←Complex.cpow_one (t:ℂ)]
    rw [←Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hip : IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
    intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
  have hiA : IntervalIntegrable (fun t:ℝ => b2 f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
  have hint : (∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
      (∫ t in (1:ℝ)..N,b2 f c t*(t:ℂ)^(-(s+1))) +
        c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNR] at ht
    dsimp [b2]
    rw [sub_mul,mul_assoc c,hp t ht]
    ring
  have hab:=b5h hf hN hs
  rw [hint,←htail] at hab
  have hpow : (N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
    nth_rw 1 [←Complex.cpow_one (N:ℂ)]
    rw [←Complex.cpow_add _ _ hn0]
    congr 1
  have hc:=b22 hNR s
  simp only [Complex.ofReal_natCast] at hc
  dsimp [bq,bs]
  rw [hab]
  simp only [b2,Nat.floor_natCast,Complex.ofReal_natCast]
  rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
  ring
lemma b5m {f : ℕ→ℂ} (hf : ∀ n,‖f n‖≤1) {ε : ℝ} (hε : 0<ε)
    {s : ℂ} (hs : 1-ε≤s.re) {N : ℕ} (_hN : 1≤N) :
    ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
      (∑' n : ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
  have hsumm : Summable (fun n : ℕ => (n:ℝ)^(-1-ε)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
    _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
      apply sum_le_sum
      intro n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hn0:=zero_lt_one.trans_le hn1
      rw [norm_mul]
      have hn0C : (n:ℂ) = ((n:ℝ):ℂ) := by simp
      rw [hn0C,Complex.norm_cpow_eq_rpow_re_of_pos hn0,Complex.neg_re]
      calc
        _≤(n:ℝ)^(-s.re):=by
          simpa using z1 (hf n) (zg hn0.le (-s.re))
        _ ≤ (n:ℝ)^(-1+ε) := z3 hn1 (by linarith)
        _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε) := by rw [←Real.rpow_add hn0]; congr 1; ring
        _ ≤ _ := z0 (Real.rpow_le_rpow hn0.le hnN (by positivity))
          (zg hn0.le _)
    _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε) := by rw [sum_mul]
    _≤_:=z1 (hsumm.sum_le_tsum _ (fun n _ => zg n.cast_nonneg _))
      (zg N.cast_nonneg _)
lemma b2T {ε N : ℝ} (hε : 0<ε) (hN : 1≤N)
    {s : ℂ} (hs : 1-ε≤s.re) :
    ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤N^ε/ε:=by
  have hn : (0:ℝ) ∉ Set.uIcc 1 N := by rw [Set.uIcc_of_le hN]; simp
  calc
    _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
      apply intervalIntegral.norm_integral_le_of_norm_le hN
        (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),Complex.neg_re]
      exact z3 ht.1.le (by linarith)
    _=(N^ε-1)/ε:=by
      rw [integral_rpow (.inl (by linarith : -1 < -1+ε))]
      have he : -1+ε+1 = ε := by ring
      simp [he]
    _ ≤ _ := zd (by linarith) hε.le
lemma b3Q {f : ℕ→ℂ} {c : ℂ} {D ε : ℝ}
    (hf0 : f 0=0) (hf : ∀ n,‖f n‖≤1) (hc : ‖c‖≤1) (hD : 0≤D)
    (hb : ∀ t,1≤t→‖b2 f c t‖≤D)
    (hε : 0<ε) (hε1 : ε≤1/2) {N : ℕ} (hN : 1≤N) {s : ℂ}
    (hs : 1-ε≤s.re) (hNs : D*(1+‖s‖)≤N) :
    ‖bq f c s‖≤((∑' n : ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNP:=zero_lt_one.trans_le hNR
  have hs0 : 0 < s.re := by linarith
  have hhalf : 1/2 ≤ s.re := by linarith
  have htail:=b1O hNP hD (bD f c)
    (fun t ht => hb t (hNR.trans ht.le)) hs0
  have hboundary : ‖b2 f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):=by
    rw [norm_mul,←Complex.ofReal_natCast N,Complex.norm_cpow_eq_rpow_re_of_pos hNP,Complex.neg_re]
    exact z1 (hb _ hNR) (zg hNP.le _)
  have hsmall : ‖b2 f c N*(N:ℂ)^(-s)‖ +
      ‖s*bs (b2 f c) N s‖≤2*(N:ℝ)^ε:=by
    have ht : D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
      apply (div_le_iff₀ hs0).mpr
      have hn:=zg hNP.le (-s.re)
      nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
    have he : (N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hNP]
      apply z3 hNR
      linarith
    calc
      _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
        nth_rw 2 [norm_mul]
        exact add_le_add hboundary (z0 (htail.trans ht) (norm_nonneg s))
      _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
        have hcoeff : D+2*‖s‖*D ≤ 2*(N:ℝ) := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (zg hNP.le (-s.re))]
      _ ≤ _ := by nlinarith [he]
  have hi : ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
    rw [norm_mul]
    exact (z1 hc (norm_nonneg _)).trans (by
      simpa using b2T hε hNR hs)
  have hp : (N:ℝ)^ε ≤ (N:ℝ)^(2*ε) := z3 hNR (by linarith)
  rw [b4U hf0 hD (fun t ht => hb t ht.le) hN hs0]
  calc
    _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
        (‖b2 f c N*(N:ℂ)^(-s)‖ +
        ‖s*bs (b2 f c) N s‖) +
        ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
      calc
        _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) - b2 f c N*(N:ℂ)^(-s) +
             s*bs (b2 f c) N s‖ +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
        _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) - b2 f c N*(N:ℂ)^(-s)‖ +
             ‖s*bs (b2 f c) N s‖) +
             ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
        _≤_:=by
          have htri:=norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (b2 f c N*(N:ℂ)^(-s))
          linarith
    _≤((∑' n : ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (b5m hf hε hs hN) hsmall) hi
    _≤((∑' n : ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
      2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by
        linarith [zd hp hε.le]
    _ = _ := by ring
lemma bX {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K∧∀ (f : ℕ→ℂ) (c : ℂ) (D : ℝ),
      f 0=0→(∀ n,‖f n‖≤1)→‖c‖≤1→0≤D →
      (∀ t,1≤t→‖b2 f c t‖≤D) →
      ∀ s : ℂ,1-ε≤s.re →
      ‖bq f c s‖≤K*((D+1)*(‖s‖+2))^(2*ε):=by
  let K₀:=(∑' n : ℕ,(n:ℝ)^(-1-ε))+2+1/ε
  have hK₀ : 0<K₀:=by
    have ht : 0≤∑' n : ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (fun n => zg n.cast_nonneg _)
    dsimp [K₀]
    positivity
  refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
  intro f c D hf0 hf hc hD hb s hs
  let B:=(D+1)*(‖s‖+2)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [norm_nonneg s]
  let N:=⌈B⌉₊
  have hBN : B≤(N:ℝ):=Nat.le_ceil B
  have hN : 1 ≤ N := by exact_mod_cast (hB.trans hBN)
  have hN2 : (N:ℝ)≤2*B:=by
    have:=Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
    change (N:ℝ)<B+1 at this
    linarith
  have hcut:=b3Q hf0 hf hc hD hb hε hε1 hN hs
    (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
  calc
    _≤K₀*(N:ℝ)^(2*ε):=hcut
    _≤K₀*(2*B)^(2*ε):=z0
      (Real.rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ B)]; ring
def bc (f : ℕ→ℂ) (n : ℕ) : ℂ:=if n=0 then 0 else f n
lemma bY (f : ℕ → ℂ) : bc f 0 = 0 := by simp [bc]
lemma bp {f : ℕ→ℂ} (hf : ∀ n,‖f n‖≤1) (n : ℕ) :
    ‖bc f n‖≤1:=by
  by_cases hn : n=0 <;> simp [bc,hn,hf]
lemma b0y (f : ℕ→ℂ) (N : ℕ) :
    ∑ n∈Icc 1 N,bc f n=∑ n∈Icc 1 N,f n:=by
  apply sum_congr rfl
  intro n hn
  simp [bc,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma b0j (f : ℕ→ℂ) (s : ℂ) :
    LSeries (bc f) s=LSeries f s:=by
  apply LSeries_congr
  intro n hn
  simp [bc,hn]
lemma bI {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖b2 (bc (fun n => χ (n : ZMod q))) 0 t‖≤q+1:=by
  simpa [b2,b0y] using b4T hχ ⌊t⌋₊
lemma bU {t : ℝ} (ht : 1≤t) :
    ‖b2 (bc (fun _ => 1)) 1 t‖≤1:=by
  simp only [b2,b0y,Finset.sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Icc,Nat.add_sub_cancel,one_mul]
  rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ht0 := (show (0:ℝ) ≤ t by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
  have:=Nat.lt_floor_add_one t
  linarith
lemma bV {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0<s.re) :
    bq (bc (fun n => χ (n : ZMod q))) 0 s=χ.LFunction s:=by
  let f:=bc (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (bq f 0) {s : ℂ | 0<s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro s hs
    exact (b09 (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => bI hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0<s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : bq f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [b0i (bp (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => bI hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [b0j,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma b3w {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ ≠ 1 →
      ∀ s : ℂ,1-ε≤s.re →
      ‖χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=bX hε hε1
  refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
  have he:=h _ 0 (q+1) (bY _) (bp (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => bI hχ t) s hs
  rw [bV hχ (by linarith)] at he
  convert he using 1
  congr 3
  ring
lemma b0k {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K∧∀ (f : ℕ→ℂ) (c : ℂ) (D : ℝ),
      f 0=0→(∀ n,‖f n‖≤1)→‖c‖≤1→0≤D →
      (∀ t,1≤t→‖b2 f c t‖≤D) →
      ∀ s : ℂ,1-ε/2≤s.re →
      ‖deriv (bq f c) s‖≤K*((D+1)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=bX hε hε1
  refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
  intro f c D hf0 hf hc hD hb s hs
  have hε2 : 0 < ε/2 := by positivity
  have hre (z:ℂ) (hz : dist z s≤ε/2) : 1-ε≤z.re:=by
    have hd:=Complex.re_le_norm (s-z)
    rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hd
    linarith
  have hd : DiffContOnCl ℂ (bq f c) (Metric.ball s (ε/2)):=by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    exact (b09 hD (fun t ht => hb t ht.le) (by
      have:=hre z (Metric.mem_closedBall.mp hz)
      linarith)).differentiableWithinAt
  have hbnd (z:ℂ) (hz : z∈Metric.sphere s (ε/2)) :
      ‖bq f c z‖≤K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
    have hdist:=Metric.mem_sphere.mp hz
    have hzR:=hre z hdist.le
    have hnorm : ‖z‖+2≤2*(‖s‖+2):=by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z-s) s
      rw [hdist] at this
      nlinarith [norm_nonneg s]
    calc
      _≤K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
      _≤K*(2*((D+1)*(‖s‖+2)))^(2*ε):=z0
        (Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hder:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
  convert hder using 1
  ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma b4i {a : ℕ→ℝ} {M r z : ℝ} (_hM : 0≤M)
    (hr : 0<r) (hz : 0≤z) (hzr : z<r)
    (hb : ∀ n,|a n|≤M/r^n) (N : ℕ) :
    |∑' n : ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):=by
  have hρ : 0≤z/r:=div_nonneg hz hr.le
  have hρ1 : z/r<1:=(div_lt_one hr).mpr hzr
  have hg:=(summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
  have hbound (n : ℕ) : ‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
    calc
      _≤(M/r^(n+N))*z^(n+N):=z1 (hb _) (pow_nonneg hz _)
      _ = M*(z/r)^(n+N) := by rw [div_pow]; ring
      _ = _ := by rw [pow_add]; ring
  have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  calc
    _=‖∑' n : ℕ,a (n+N)*z^(n+N)‖:=(Real.norm_eq_abs _).symm
    _≤∑' n : ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
    _≤∑' n : ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma b2U {a : ℕ→ℝ} {R M r z : ℝ} {N : ℕ}
    (hM : 0≤M) (hr : 0<r) (hz : 1<z) (hzr : z<r)
    (hb : ∀ n,|a n|≤M/r^n) (ha0 : 1-R≤a 0)
    (ha : ∀ n,-R≤a n) (hN : 1≤N)
    (hvalue : (∑' n : ℕ,a n*z^n)≤R/(z-1))
    (htail : M*(z/r)^N/(1-z/r)≤1/2) :
    (z-1)/2≤R*z^N:=by
  have heach : ∀ n,(if n=0 then 1 else (0:ℝ)) - R*z^n≤a n*z^n:=by
    intro n
    by_cases hn : n=0
    · simpa [hn] using ha0
    · simp only [hn,↓reduceIte,zero_sub]
      nlinarith [z1 (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
  have hsum:=z5 (s:=range N) (fun n _ => heach n)
  have hzero : (∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:=by
    simp [show 0 < N by omega]
  rw [sum_sub_distrib,hzero,←mul_sum] at hsum
  have htail':=b4i hM hr (zero_lt_one.trans hz).le hzr hb N
  have ht : -(1/2:ℝ)≤∑' n : ℕ,a (n+N)*z^(n+N):=by
    have:=(abs_le.mp (htail'.trans htail)).1
    linarith
  have hs : Summable (fun n : ℕ => a n*z^n):=by
    have hρ : 0 ≤ z/r := by positivity
    have hρ1 : z/r<1:=(div_lt_one hr).mpr hzr
    apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
    calc
      _≤(M/r^n)*z^n:=z1 (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
      _ = M*(z/r)^n := by rw [div_mul_eq_mul_div,div_pow]; ring
  have hdecomp:=hs.sum_add_tsum_nat_add N
  have hm : 1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n) := by linarith
  have hgeom:=geom_sum_mul z N
  have hv:=(le_div_iff₀ (sub_pos.mpr hz)).mp
    (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
      rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
      exact hm)
  have hid : R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:=by
    rw [mul_assoc R,hgeom]
    ring
  rw [hid] at hv
  linarith
noncomputable def bj (H : ℂ→ℂ) (n : ℕ) : ℝ :=
  (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma b45 {H : ℂ→ℂ} {r z : ℝ}
    (hf : DifferentiableOn ℂ H (Metric.ball 2 r)) (hz : |z|<r) :
    HasSum (fun n => bj H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
  have hmem : ((2-z:ℝ):ℂ)∈Metric.ball (2:ℂ) r:=by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
    simpa [he,Complex.norm_real,Real.norm_eq_abs] using hz
  have hs:=(Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
  change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
    ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
  convert hs using 1
  funext n
  dsimp [bj]
  have he : ((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ) := by push_cast; ring
  rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n * (z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
  have hmul : (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
      ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n := by ring
  rw [hmul]
  simp only [←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
lemma b39 {H : ℂ→ℂ} {r M : ℝ} (hr : 0<r)
    (hf : DiffContOnCl ℂ H (Metric.ball 2 r))
    (hb : ∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n : ℕ) :
    |bj H n|≤M/r^n:=by
  have hder:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
  have hfact : (n.factorial:ℝ) ≠ 0 := by positivity
  calc
    _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
    _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖ := by simp [norm_pow]
    _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n) := by gcongr
    _ = _ := by field_simp
lemma b4p (R : ℝ) (n : ℕ) :
    bj (fun s : ℂ => (R:ℂ)/(s-1)) n=R:=by
  unfold bj
  simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
  have hi : iteratedDeriv n (fun s : ℂ => (s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
    rw [iteratedDeriv_eq_iterate]
    simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
      congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
  rw [hi]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [←mul_pow]; simp
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
    calc
      _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial) := by ring
      _ = _ := by rw [hp,inv_mul_cancel₀ hf]; ring
  rw [he,Complex.ofReal_re]
lemma b4I {F G : ℂ→ℂ} (hF : AnalyticAt ℂ F 2)
    (hG : AnalyticAt ℂ G 2) (n : ℕ) :
    bj (fun s => F s-G s) n=bj F n-bj G n:=by
  unfold bj
  have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
  change iteratedDeriv n (fun s => F s-G s) 2=_ at hd
  rw [hd,mul_sub,Complex.sub_re]
open scoped ComplexOrder in
lemma b23 {a : ℕ→ℂ} (ha : ∀ n,0≤a n)
    (hc : LSeries.abscissaOfAbsConv a<(2:ℝ)) (n : ℕ) :
    0≤bj (LSeries a) n:=by
  have h:=LSeries.iteratedDeriv_alternating ha hc n
  have hf : (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ := by positivity
  have hr:=(Complex.nonneg_iff.mp h).1
  unfold bj
  have he : (-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
      (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2) := by ring
  rw [he]
  simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma b4J {a : ℕ→ℂ} (ha : ∀ n,0≤a n)
    (ha1 : 1≤a 1) (hc : LSeries.abscissaOfAbsConv a<(2:ℝ)) :
    1≤(LSeries a 2).re:=by
  have hs : LSeriesSummable a 2 := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
  have hl:=hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
  have hterm : LSeries.term a 2 1 = a 1 := by simp
  rw [hterm] at hl
  exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma b24 {H : ℂ→ℂ} {a : ℕ→ℂ} {R : ℝ}
    (ha : ∀ n,0≤a n) (ha1 : 1≤a 1)
    (hc : LSeries.abscissaOfAbsConv a<(2:ℝ))
    (he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
    1-R≤(H 2).re∧∀ n,-R≤bj H n:=by
  have hL : AnalyticAt ℂ (LSeries a) 2 := LSeries_analyticOnNhd a 2 (by simpa using hc)
  have hP : AnalyticAt ℂ (fun s : ℂ => (R:ℂ)/(s-1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  constructor
  · rw [he.self_of_nhds]
    have h:=b4J ha ha1 hc
    simp only [show (2:ℂ)-1=1 by norm_num,div_one,Complex.sub_re,Complex.ofReal_re]
    linarith
  · intro n
    unfold bj
    rw [he.iteratedDeriv_eq]
    change -R≤bj (fun s => LSeries a s-(R:ℂ)/(s-1)) n
    rw [b4I hL hP,b4p]
    linarith [b23 ha hc n]
lemma b46 {a : ℕ→ℝ} {R A Q z ε : ℝ}
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q)
    (hz : 1<z) (hz1 : z≤5/4) (hzε : 60*(z-1)≤ε)
    (hb : ∀ n,|a n|≤(A*Q^4)/(3/2)^n)
    (ha0 : 1-R≤a 0) (ha : ∀ n,-R≤a n)
    (hv : (∑' n : ℕ,a n*z^n)≤R/(z-1)) :
    ((z-1)/(2*z))*Q^(-ε)≤R:=by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hz0 : 0 < z := by linarith
  have hlogz : 0<Real.log z:=Real.log_pos hz
  let N : ℕ:=⌈60*Real.log Q⌉₊
  have hNlo : 60*Real.log Q≤(N:ℝ):=Nat.le_ceil _
  have hNhi : (N:ℝ) < 60*Real.log Q+1 := Nat.ceil_lt_add_one (by positivity)
  have hN : 1≤N:=by
    have : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne'))
  have hρ : 0 ≤ z/(3/2) := by positivity
  have hρ1 : z/(3/2) ≤ 5/6 := by linarith
  have hlogρ : Real.log (5/6:ℝ) ≤ -(1/6:ℝ):=by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/6)
    linarith
  have hdecay : (z/(3/2))^N≤Q^(-10:ℝ):=by
    calc
      _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ hρ1 N
      _=Real.exp (Real.log (5/6:ℝ)*(N:ℝ)):=by
        rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5/6)]
      _≤Real.exp (Real.log Q*(-10)):=by
        apply Real.exp_le_exp.mpr
        have hN0 : (0:ℝ)≤N:=z6 N
        nlinarith [z1 hlogρ hN0]
      _=_:=(Real.rpow_def_of_pos hQ0 _).symm
  have htail : (A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
    have hden : 0 < 1-z/(3/2) := by linarith
    have hpow : Q^4*Q^(-10:ℝ)≤Q⁻¹:=by
      calc
        _=Q^(-6:ℝ):=by
          rw [←Real.rpow_natCast,←Real.rpow_add hQ0]
          norm_num
        _ ≤ Q^(-1:ℝ) := z3 hQ1 (by norm_num)
        _=Q⁻¹:=Real.rpow_neg_one Q
    have hp : (A*Q^4)*(z/(3/2))^N≤A/Q:=by
      calc
        _ ≤ (A*Q^4)*Q^(-10:ℝ) := z0 hdecay (by positivity)
        _ ≤ A*Q⁻¹ := by rw [mul_assoc]; exact z0 hpow hA
        _ = _ := by rw [div_eq_mul_inv]
    have hAQ : A/Q ≤ 1/12 := (div_le_iff₀ hQ0).mpr (by linarith)
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hres := b2U (by positivity : (0:ℝ) ≤ A*Q^4)
    (by norm_num : (0:ℝ) < 3/2) hz (by linarith : z < 3/2) hb ha0 ha hN hv htail
  have hzpow : z^N≤z*Q^ε:=by
    have hlogz' : 60*Real.log z≤ε:=by
      have:=Real.log_le_sub_one_of_pos hz0
      linarith
    calc
      _ = Real.exp (Real.log z*(N:ℝ)) := by rw [←Real.rpow_natCast,Real.rpow_def_of_pos hz0]
      _≤Real.exp (Real.log z+(Real.log Q)*ε):=by
        apply Real.exp_le_exp.mpr
        have h1:=z0 hNhi.le hlogz.le
        have h2:=z0 hlogz' hlogQ.le
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hz0,Real.rpow_def_of_pos hQ0]
  have hR : 0≤R:=by
    by_contra! h
    have:=mul_neg_of_neg_of_pos h (pow_pos hz0 N)
    linarith
  have hres' : (z-1)/2≤R*(z*Q^ε):=hres.trans (z0 hzpow hR)
  rw [Real.rpow_neg hQ0.le,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hQ0 ε)).mpr
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*z)).mpr
  nlinarith
open Complex Filter Topology Finset Set MeasureTheory
noncomputable def br : ℂ→ℂ :=
  bq (bc (fun _ => 1)) 1
lemma b05 {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ br s :=
  b09 zero_le_one (fun _ ht => bU ht.le) hs
lemma b3j {s : ℂ} (hs : 1<s.re) :
    br s=riemannZeta s-1/(s-1):=by
  rw [br,b0i (bp (by simp))
    zero_le_one (fun _ ht => bU ht.le) hs,b0j]
  rw [show (fun _ : ℕ => (1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma b3x {s : ℂ} (hs : 0<s.re) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s=(s-1)*br s+1:=by
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) {s : ℂ | 0<s.re} :=
    fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
  have hG : AnalyticOnNhd ℂ (fun s : ℂ => (s-1)*br s+1) {s : ℂ | 0<s.re}:=by
    apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
    intro z hz
    exact (((differentiableAt_id.sub_const 1).mul (b05 hz)).add_const 1).differentiableWithinAt
  have he : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
      fun s : ℂ => (s-1)*br s+1:=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    have hz1 : z ≠ 1 := by intro h; simp [h] at hz
    rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      b3j hz]
    field_simp
    ring
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num) he hs
lemma b3y {s : ℂ} (hs : 0<s.re) (hs1 : s ≠ 1) :
    br s=riemannZeta s-1/(s-1):=by
  have h:=b3x hs
  rw [DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs1,
    DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] at h
  have hn : s-1 ≠ 0:=sub_ne_zero.mpr hs1
  apply (mul_left_cancel₀ hn)
  rw [mul_sub,mul_div_cancel₀ _ hn]
  linear_combination -h
lemma b1o {f : ℕ→ℂ} {c : ℂ} {D : ℝ} (hD : 0≤D)
    (hb : ∀ t,1<t→‖b2 f c t‖≤D) {s : ℂ} (hs : 0<s.re) :
    ‖bq f c s‖≤‖c‖+‖s‖*D/s.re:=by
  have h:=b1O zero_lt_one hD (bD f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _≤‖c‖+‖s*bs (b2 f c) 1 s‖:=norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
lemma b0I {s : ℂ} (hs : s∈Metric.closedBall 2 (7/4:ℝ)) :
    (1/4:ℝ)≤s.re∧‖s‖≤4:=by
  have hd:=Metric.mem_closedBall.mp hs
  have hr:=Complex.re_le_norm ((2:ℂ)-s)
  rw [Complex.sub_re,←dist_eq_norm,dist_comm] at hr
  have hn : ‖s‖ ≤ dist s 2+‖(2:ℂ)‖ := by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
  norm_num at hr hn
  constructor <;> linarith
lemma b0F {s : ℂ} (hs : s∈Metric.closedBall 2 (7/4:ℝ)) :
    ‖br s‖≤17:=by
  obtain ⟨hre,hnorm⟩:=b0I hs
  have hp : 0 < s.re := by linarith
  have h:=b1o zero_le_one (fun _ ht => bU ht.le) hp
  change ‖br s‖≤_ at h
  norm_num at h
  have hq : ‖s‖/s.re ≤ 16 := (div_le_iff₀ hp).mpr (by linarith)
  linarith
lemma b07 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s∈Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
  obtain ⟨hre,hnorm⟩:=b0I hs
  have hp : 0 < s.re := by linarith
  have hb := b1o (by positivity : (0:ℝ) ≤ q+1)
    (fun t _ => bI hχ t) hp
  rw [bV hχ hp] at hb
  simp only [norm_zero,zero_add] at hb
  apply hb.trans
  apply (div_le_iff₀ hp).mpr
  nlinarith [z6 (α:=ℝ) q]
noncomputable def bG (P : ℂ→ℂ) (s : ℂ) : ℂ :=
  br s*P s+dslope P 1 s
lemma b16 {P : ℂ→ℂ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re}) :
    DifferentiableOn ℂ (bG P) {s : ℂ | 0<s.re}:=by
  have hs : {s : ℂ | 0<s.re}∈𝓝 (1:ℂ) :=
    (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
  have hd:=(Complex.differentiableOn_dslope hs).mpr hP
  have hz : DifferentiableOn ℂ br {s : ℂ | 0<s.re} :=
    fun s hs => (b05 hs).differentiableWithinAt
  exact (hz.mul hP).add hd
lemma b1p {P : ℂ→ℂ} {s : ℂ} (hs : 0<s.re) (hs1 : s ≠ 1) :
    bG P s=riemannZeta s*P s-P 1/(s-1):=by
  rw [bG,b3y hs hs1,dslope_of_ne P hs1,slope_def_field]
  ring
lemma b3a {P : ℂ→ℂ} {B : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re}) (_hB : 0≤B)
    (hb : ∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤B) :
    DiffContOnCl ℂ (bG P) (Metric.ball 2 (3/2:ℝ)) ∧
      ∀ s∈Metric.closedBall (2:ℂ) (3/2:ℝ),‖bG P s‖≤21*B:=by
  have hsRe (s : ℂ) (hs : s∈Metric.closedBall 2 (7/4:ℝ)) : 0<s.re:=by
    have:=(b0I hs).1
    linarith
  have hder (s : ℂ) (hs : s∈Metric.closedBall 2 (3/2:ℝ)) : ‖deriv P s‖≤4*B:=by
    have hsub : Metric.closedBall s (1/4:ℝ)⊆Metric.closedBall (2:ℂ) (7/4:ℝ):=by
      intro z hz
      have hdist:=dist_triangle z s (2:ℂ)
      have hz':=Metric.mem_closedBall.mp hz
      have hs':=Metric.mem_closedBall.mp hs
      apply Metric.mem_closedBall.mpr
      linarith
    have hdiff : DiffContOnCl ℂ P (Metric.ball s (1/4:ℝ)):=by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num : (1/4:ℝ) ≠ 0)]
      exact hP.mono (fun z hz => hsRe z (hsub hz))
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
      hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    convert h using 1;ring
  have hone : (1:ℂ)∈Metric.closedBall (2:ℂ) (3/2:ℝ):=by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hdslope (s : ℂ) (hs : s∈Metric.closedBall 2 (3/2:ℝ)) : ‖dslope P 1 s‖≤4*B:=by
    by_cases hs1 : s=1
    · subst s
      simpa only [dslope_same] using hder 1 hone
    · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
      have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hP z (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
          ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
            (hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
  constructor
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (3/2:ℝ) ≠ 0)]
    exact (b16 hP).mono
      (fun z hz => hsRe z (Metric.closedBall_subset_closedBall (by norm_num) hz))
  · intro s hs
    have hs' := Metric.closedBall_subset_closedBall (by norm_num : (3/2:ℝ) ≤ 7/4) hs
    calc
      _≤‖br s*P s‖+‖dslope P 1 s‖:=norm_add_le _ _
      _ ≤ 17*B+4*B := by rw [norm_mul]; gcongr; exact b0F hs'; exact hb s hs'; exact hdslope s hs
      _ = _ := by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def PrimePowerEq (p : ℕ) (f g : ArithmeticFunction ℂ) : Prop :=
  ∀ k : ℕ,f (p^k)=g (p^k)
lemma PrimePowerEq.refl (p : ℕ) (f : ArithmeticFunction ℂ) : PrimePowerEq p f f:=fun _ => rfl
lemma PrimePowerEq.mul {p : ℕ} (hp : p.Prime) {f f' g g' : ArithmeticFunction ℂ}
    (hf : PrimePowerEq p f f') (hg : PrimePowerEq p g g') : PrimePowerEq p (f*g) (f'*g'):=by
  intro k
  simp only [ArithmeticFunction.mul_apply]
  apply z4 rfl
  intro x hx
  obtain ⟨i,hi,hxi⟩:=(Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
  obtain ⟨j,hj,hxj⟩:=(Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp
    (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
  rw [hxi,hxj,hf,hg]
lemma b4z {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p^k)=1:=by
  simp [hp.ne_zero]
lemma b4V {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 : ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
  cases k with
  | zero => simp
  | succ k =>
    have hn : p^(k+1) ≠ 1:=by
      have h : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hp.ne_one]
lemma bH {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime) (k : ℕ) :
    toArithmeticFunction (χ ·) (p^k)=χ (p : ZMod q)^k:=by
  simp [toArithmeticFunction,hp.ne_zero]
lemma b0e {f g : ArithmeticFunction ℂ}
    (hf : ∀ n,0≤f n) (hg : ∀ n,0≤g n) (n : ℕ) : 0≤(f*g) n:=by
  rw [ArithmeticFunction.mul_apply]
  exact zf (fun x _ => mul_nonneg (hf x.1) (hg x.2))
noncomputable def bb {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) : ArithmeticFunction ℂ :=
  ArithmeticFunction.zeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
    (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma b0f {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    (bb χ ψ).IsMultiplicative:=by
  exact ((isMultiplicative_zeta.natCast.mul (DirichletCharacter.isMultiplicative_toArithmeticFunction χ)).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ)).mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction χ).pmul (DirichletCharacter.isMultiplicative_toArithmeticFunction ψ))
lemma b0N {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) :
    bb χ ψ=bb ψ χ:=by
  unfold bb
  rw [ArithmeticFunction.pmul_comm]
  ring
lemma b25 {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q)=0) :
    PrimePowerEq p (bb χ ψ) ψ.zetaMul:=by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) 1:=by
    intro k
    rw [bH χ hp,hχ,b4V hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
    intro k
    rw [ArithmeticFunction.pmul_apply,bH χ hp,bH ψ hp,
      hχ,←mul_pow,zero_mul,b4V hp]
  have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  simpa only [mul_one,bb,DirichletCharacter.zetaMul] using h
lemma b2g {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q)=1) :
    PrimePowerEq p (bb χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
  have hf : PrimePowerEq p (toArithmeticFunction (χ ·)) ArithmeticFunction.zeta:=by
    intro k
    rw [bH χ hp,hχ,one_pow,b4z hp]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      (toArithmeticFunction (ψ ·)):=by
    intro k
    rw [ArithmeticFunction.pmul_apply,bH χ hp,hχ,one_pow,one_mul]
  have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp hf).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*ArithmeticFunction.zeta*
      toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,bb] using h
lemma b3R {q r p : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (hp : p.Prime)
    (hχ : χ (p : ZMod q) = -1) (hψ : ψ (p : ZMod r) = -1) :
    PrimePowerEq p (bb χ ψ) (χ.zetaMul*χ.zetaMul):=by
  have hg : PrimePowerEq p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
    intro k
    rw [bH ψ hp,bH χ hp,hχ,hψ]
  have hh : PrimePowerEq p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
      ArithmeticFunction.zeta:=by
    intro k
    rw [ArithmeticFunction.pmul_apply,bH χ hp,bH ψ hp,
      hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,b4z hp]
  have h:=((PrimePowerEq.refl p (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).mul hp
    (PrimePowerEq.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
  have he : (ArithmeticFunction.zeta : ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
      toArithmeticFunction (χ ·)*ArithmeticFunction.zeta=χ.zetaMul*χ.zetaMul:=by
    unfold DirichletCharacter.zetaMul
    ring
  simpa only [he,bb] using h
lemma b2t {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) (n : ℕ) :
    0≤bb χ ψ n:=by
  have hp (p : ℕ) (hp : p.Prime) (k : ℕ) : 0≤bb χ ψ (p^k):=by
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
    · rw [b25 χ ψ hp h0 k]
      exact DirichletCharacter.zetaMul_nonneg hψ _
    · rw [b2g χ ψ hp h1 k]
      exact b0e (DirichletCharacter.zetaMul_nonneg hψ)
        (DirichletCharacter.zetaMul_nonneg hψ) _
    · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
      · rw [b0N χ ψ,b25 ψ χ hp h0 k]
        exact DirichletCharacter.zetaMul_nonneg hχ _
      · rw [b0N χ ψ,b2g ψ χ hp h1 k]
        exact b0e (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
      · rw [b3R χ ψ hp hm hm' k]
        exact b0e (DirichletCharacter.zetaMul_nonneg hχ)
          (DirichletCharacter.zetaMul_nonneg hχ) _
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  · simpa only [(b0f χ ψ).multiplicative_factorization _ hn,
      Finsupp.prod,Nat.support_factorization] using
      Finset.prod_nonneg (fun p hp' => hp p (Nat.prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma b4q {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ^2=1)
    (a : ZMod q) : (χ a).im=0:=by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma b4K {f : ℕ→ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n,(f n).im=0) (hc : c.im=0) (hD : 0≤D)
    (hb : ∀ t,1<t→‖b2 f c t‖≤D) {x : ℝ} (hx : 0<x) :
    (bq f c x).im=0:=by
  have hi:=b0r zero_lt_one hD (bD f c) hb
    (show 0<(x:ℂ).re from hx)
  have he : (bs (b2 f c) 1 x).im=0:=by
    unfold bs
    change RCLike.im (∫ t in Ioi (1:ℝ),b2 f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
    rw [←integral_im hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : ((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
      rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
        ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le : 0≤t)]
      rfl
    change (b2 f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
    rw [Complex.mul_im,hp,mul_zero,zero_add]
    have hz : (b2 f c t).im=0 := by simp [b2,Complex.mul_im,hc,hf]
    rw [hz,zero_mul]
  simp [bq,Complex.mul_im,hc,he]
lemma bQ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) {x : ℝ} (hx : 0<x) : (χ.LFunction x).im=0:=by
  rw [←bV hχ hx]
  apply b4K _ (by simp) (by positivity : (0:ℝ)≤q+1)
    (fun t _ => bI hχ t) hx
  intro n
  simp only [bc]
  split_ifs <;> simp [b4q hχ2]
lemma bB {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s:=by
  apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
  exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma b0v {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    LSeries (toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))) s=χ.LFunction s:=by
  rw [χ.LFunction_eq_LSeries hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma b1P {s : ℂ} (hs : 1<s.re) :
    LSeries (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s=riemannZeta s:=by
  rw [←LSeries_one_eq_riemannZeta hs]
  apply LSeries_congr
  intro n hn
  simp [hn]
lemma b3z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) : LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
  have hz : LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s:=by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
    intro n hn
    simp [hn]
  rw [DirichletCharacter.zetaMul,ArithmeticFunction.LSeries_mul' hz
    (bB χ hs),b0v χ hs,b1P hs]
open scoped ComplexOrder in
lemma b1v {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ2 : χ^2=1) {x : ℝ} (hx : 1<x) :
    0<(χ.LFunction x).re:=by
  have hp:=LSeries.positive (DirichletCharacter.zetaMul_nonneg hχ2)
    (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
  rw [b3z χ hx] at hp
  have hr:=(Complex.pos_iff.mp hp).1
  rw [Complex.mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
  exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma b2u {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) (hχ2 : χ^2=1) : 0<(χ.LFunction 1).re:=by
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hn : 0≤(χ.LFunction 1).re:=by
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun x : ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (b1v hχ2 hx).le
  refine lt_of_le_of_ne hn ?_
  intro he
  apply DirichletCharacter.LFunction_apply_one_ne_zero hχ
  apply Complex.ext
  · simpa using he.symm
  · simpa using bQ hχ hχ2 (x:=1) zero_lt_one
lemma b1i {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β : ℝ} (hβ : 0<β) (hβ1 : β≤1)
    (hz : ∀ x∈Set.Icc β 1,χ.LFunction x≠0) : 0<(χ.LFunction β).re:=by
  by_contra! hn
  have hc : Continuous (fun x : ℝ => (χ.LFunction x).re) :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
    (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
      ⟨hn,(b2u hχ hχ2).le⟩)
  apply hz x hx
  apply Complex.ext
  · simpa using hxe
  · simpa using bQ hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
noncomputable def bg {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : DirichletCharacter ℂ (q*r) :=
  χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma b55 {q m : ℕ} (χ : DirichletCharacter ℂ q) (hqm : q∣m)
    {n : ℕ} (hn : n.Coprime m) :
    χ.changeLevel hqm (n : ZMod m)=χ (n : ZMod q):=by
  have h:=χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
  simp only [ZMod.coe_unitOfCoprime] at h
  rw [ZMod.cast_natCast hqm] at h
  exact h
lemma b4r {q r n : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) : bg χ ψ (n : ZMod (q*r))=
      χ (n : ZMod q)*ψ (n : ZMod r):=by
  by_cases hn : n.Coprime (q*r)
  · simp only [bg,MulChar.mul_apply,b55 _ _ hn]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    by_cases hq : n.Coprime q
    · have hr : ¬n.Coprime r:=fun hr => hn (hq.mul_right hr)
      rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
    · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma b3A {q r : ℕ} {χ : DirichletCharacter ℂ q}
    {ψ : DirichletCharacter ℂ r} (hχ : χ^2=1) (hψ : ψ^2=1) :
    (bg χ ψ)^2=1:=by
  simp [bg,mul_pow,←map_pow,hχ,hψ]
lemma b1w {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ2 : ψ^2=1) (hqr : q≠r) :
    bg χ ψ≠1:=by
  intro h
  have h2 : (ψ.changeLevel (dvd_mul_left r q))^2=1 := by rw [←map_pow,hψ2,map_one]
  have he : χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
    calc
      _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
          ψ.changeLevel (dvd_mul_left r q) := by rw [mul_assoc,←pow_two,h2,mul_one]
      _ = _ := by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
  have hc:=congrArg DirichletCharacter.conductor he
  rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
    hχ,hψ] at hc
  exact hqr hc
lemma b0g {q r : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ r) :
    toArithmeticFunction (bg χ ψ ·)=
      (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · rw [ArithmeticFunction.pmul_apply]
    simp [toArithmeticFunction,hn,b4r]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma b1d {P : ℂ→ℂ} {a : ℕ→ℂ} {A B Q β ε : ℝ}
    (hP : DifferentiableOn ℂ P {s : ℂ | 0<s.re})
    (hB : 0≤B) (hb : ∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤B)
    (hA : 0≤A) (hQ : 2≤Q) (hQA : 12*A≤Q) (hBQ : 21*B≤A*Q^4)
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (ha : ∀ n,0≤a n) (ha1 : 1≤a 1) (haC : LSeries.abscissaOfAbsConv a≤1)
    (haP : ∀ s : ℂ,1<s.re→LSeries a s=riemannZeta s*P s)
    (hvalue : (riemannZeta β*P β).re≤0) (hreal : (P 1).im=0) :
    ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
  let H:=bG P
  have hR : P 1=((P 1).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨hf,hbound⟩:=b3a hP hB hb
  have he : H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):=by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)<(2:ℂ).re))] with s hs
    have hs1 : s≠1 := by intro h; simp [h] at hs
    rw [show H s=bG P s from rfl,b1p (by linarith) hs1,
      ←haP s hs,hR]
    simp only [Complex.ofReal_re]
  have hac : LSeries.abscissaOfAbsConv a<(2:ℝ) := haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
  obtain ⟨ha0,han⟩:=b24 ha ha1 hac he
  have hz : 1<2-β := by linarith
  have hz0 : 0<2-β := by linarith
  have hzr : 2-β<(3/2:ℝ) := by linarith
  have hv : (∑' n : ℕ,bj H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
    rw [(b45 hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
    have hβ0 : 0<β := by linarith
    have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show (2-(2-β):ℝ)=β by ring]
    change (bG P β).re≤_
    rw [b1p hβ0 hβne,Complex.sub_re,hR,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re]
    have hid : (P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by
      rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
    simp only [Complex.ofReal_one,Complex.ofReal_re]
    rw [hid,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left hvalue
  have hn (n : ℕ) : |bj H n|≤(A*Q^4)/(3/2)^n:=by
    apply (b39 (by norm_num : (0:ℝ)<3/2) hf
      (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
  have hr := b46 (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
    (by simpa [bj] using ha0) han hv
  convert hr using 1
  congr 2
  ring
lemma b4W {β : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) :
    (riemannZeta β).re<0:=by
  have hβ0 : 0<β := by linarith
  have hβne : (β:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hmem : (β:ℂ)∈Metric.closedBall 2 (7/4:ℝ):=by
    rw [Metric.mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : β-2<0)]
    linarith
  have hb:=(Complex.re_le_norm (br β)).trans (b0F hmem)
  rw [b3y hβ0 hβne,Complex.sub_re,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_div,Complex.ofReal_re] at hb
  have hd : 1/(β-1)≤-100 := (div_le_iff_of_neg (by linarith : β-1<0)).mpr (by linarith)
  linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma b0G {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (ArithmeticFunction.zeta : ArithmeticFunction ℂ) s:=by
  apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
  intro n hn
  simp [hn]
lemma b26 {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (bb χ ψ) s:=by
  rw [bb,←b0g]
  exact ArithmeticFunction.LSeriesSummable_mul
    (ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul (b0G hs) (bB χ hs))
      (bB ψ hs)) (bB (bg χ ψ) hs)
lemma b4s {q r : ℕ} [NeZero q] [NeZero r]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) {s : ℂ} (hs : 1<s.re) :
    LSeries (bb χ ψ) s=
      riemannZeta s*(χ.LFunction s*ψ.LFunction s*(bg χ ψ).LFunction s):=by
  have hz:=b0G hs
  have hχ:=bB χ hs
  have hψ:=bB ψ hs
  have hp:=bB (bg χ ψ) hs
  rw [bb,←b0g,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ) hp,
    ArithmeticFunction.LSeries_mul' (ArithmeticFunction.LSeriesSummable_mul hz hχ) hψ,
    ArithmeticFunction.LSeries_mul' hz hχ,b1P hs,
    b0v χ hs,b0v ψ hs,
    b0v (bg χ ψ) hs]
  ring
lemma b1L {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ≠1) (hχ2 : χ^2=1)
    {β ε : ℝ} (hβ : 99/100≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (4032:ℝ)≤q+1) (hz : ∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  have hQ : (2:ℝ)≤q+1 := by linarith
  have hpow : (q:ℝ)+1≤((q:ℝ)+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hv : (riemannZeta β*χ.LFunction β).re≤0:=by
    rw [Complex.mul_re,bQ hχ hχ2 (by linarith),mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (b4W hβ hβ1).le
      (b1i hχ hχ2 (by linarith) hβ1.le hz).le
  apply le_trans _ (Complex.re_le_norm _)
  apply b1d (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn (by positivity)
    (fun s hs => b07 hχ hs) (by norm_num) hQ
    (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
    (DirichletCharacter.zetaMul_nonneg hχ2)
    (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
    (fun s hs => b3z χ hs) hv
    (by simpa using bQ hχ hχ2 (x:=1) zero_lt_one)
lemma b4t {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hψ : ψ≠1) (hp : bg χ ψ≠1)
    {s : ℂ} (hs : s∈Metric.closedBall 2 (7/4:ℝ)) :
    ‖χ.LFunction s*ψ.LFunction s*(bg χ ψ).LFunction s‖≤
      16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
  have hq0 : (0:ℝ)≤q:=z6 q
  have hr0 : (0:ℝ)≤r:=z6 r
  have hp':=b07 hp hs
  simp only [Nat.cast_mul] at hp'
  calc
    _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
      simp only [norm_mul]
      gcongr
      · exact b07 hχ hs
      · exact b07 hψ hs
    _ ≤ _ := by nlinarith [mul_nonneg hq0 hr0]
lemma b1T {q r : ℕ} [NeZero q] [NeZero r]
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ r}
    (hχ : χ≠1) (hχ2 : χ^2=1) (hψ : ψ≠1) (hψ2 : ψ^2=1)
    (hp : bg ψ χ≠1) {β ε : ℝ}
    (hβ : 3/4≤β) (hβ1 : β<1) (hβε : 60*(1-β)≤ε)
    (hq : (12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1 : (2:ℝ)≤q+1)
    (hz : ψ.LFunction β=0) :
    ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
      ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(bg ψ χ).LFunction 1‖:=by
  let P:=fun s => ψ.LFunction s*χ.LFunction s*(bg ψ χ).LFunction s
  have hd : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hψ).mul
      (DirichletCharacter.differentiable_LFunction hχ)).mul
      (DirichletCharacter.differentiable_LFunction hp)
  have hpow : ((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : ∀ s∈Metric.closedBall (2:ℂ) (7/4:ℝ),
      ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs => b4t hψ hχ hp hs
  have hiψ : (ψ.LFunction 1).im=0 := by simpa using bQ hψ hψ2 (x:=1) zero_lt_one
  have hiχ : (χ.LFunction 1).im=0 := by simpa using bQ hχ hχ2 (x:=1) zero_lt_one
  have hip : ((bg ψ χ).LFunction 1).im=0:=by
    simpa using bQ hp (b3A hψ2 hχ2) (x:=1) zero_lt_one
  have hreal : (P 1).im=0 := by simp [P,Complex.mul_im,hiψ,hiχ,hip]
  have hR:=b1d (P:=P) (a:=bb ψ χ)
    (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
    hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
    (by nlinarith [z0 hpow (by positivity : (0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
    hβ hβ1 hβε (b2t hψ2 hχ2)
    (by simp only [(b0f ψ χ).map_one,le_refl])
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun s hs => b26 ψ χ hs))
    (fun s hs => b4s ψ χ hs) (by simp [P,hz]) hreal
  have:=hR.trans (Complex.re_le_norm (P 1))
  simpa only [P,norm_mul] using this
lemma b3S {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c Q₀ : ℝ,0<c∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→χ≠1→χ^2=1→Q₀≤(q:ℝ)+1→c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  classical
  let β₀ : ℝ:=1-ε/240
  have hβ₀ : 99/100≤β₀ := by dsimp [β₀]; linarith
  have hβ₀1 : β₀<1 := by dsimp [β₀]; linarith
  by_cases hex : ∃ r : ℕ,∃ ψ : DirichletCharacter ℂ (r+1),
      ψ.IsPrimitive∧ψ≠1∧ψ^2=1∧∃ β∈Set.Icc β₀ 1,ψ.LFunction β=0
  · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:=hex
    have hβ1 : β<1:=lt_of_le_of_ne hβI.2 (by
      intro he
      apply DirichletCharacter.LFunction_apply_one_ne_zero hψ
      simpa [he] using hzero)
    have hβ : 99/100≤β:=hβ₀.trans hβI.1
    have hβε : 60*(1-β)≤ε/2 := by dsimp [β₀] at hβI; linarith [hβI.1]
    obtain ⟨K,hK,hgrowth⟩ := b3w (by linarith : 0<ε/4)
      (by linarith : ε/4≤1/2)
    let D : ℝ:=3*((r:ℝ)+3)
    let U : ℝ:=‖ψ.LFunction 1‖*K*D^(ε/2)
    have hD : 0<D := by dsimp [D]; positivity
    have hU : 0<U:=by
      exact mul_pos (mul_pos (norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)) hK)
        (Real.rpow_pos_of_pos hD _)
    let c : ℝ:=(1-β)/(2*(2-β))/U
    have hc : 0<c := div_pos (div_pos (by linarith) (by linarith)) hU
    refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
    intro q _ χ hχprim hχ hχ2 hq
    have hq1 : (2:ℝ)≤q+1 := by have := (le_max_right _ _).trans hq; have : (0:ℝ)≤r := z6 r; linarith
    have hqr : r+1≠q:=by
      have hr:=(le_max_right _ _).trans hq
      intro he
      rw [←he] at hr
      push_cast at hr
      linarith
    have hp : bg ψ χ≠1 :=
      b1w hψprim hχprim hχ2 hqr
    have hl:=b1T hχ hχ2 hψ hψ2 hp
      (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
    have hb := hgrowth ((r+1)*q) (bg ψ χ) hp 1 (by simp; linarith)
    have hQ0 : 0<(q:ℝ)+1 := by positivity
    have he : 2*(ε/4)=ε/2 := by ring
    rw [he] at hb
    have hbase : (((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1) := by push_cast; nlinarith [z6 (α:=ℝ) q,z6 (α:=ℝ) r]
    have hb' : ‖(bg ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
      apply hb.trans
      simp only [norm_one]
      calc
        K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤K*(D*((q:ℝ)+1))^(ε/2):=by
          apply z0 _ hK.le
          apply Real.rpow_le_rpow (by positivity) _ (by linarith)
          dsimp [D]
          nlinarith
        _ = _ := by rw [Real.mul_rpow hD.le hQ0.le]; ring
    have hupper : ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(bg ψ χ).LFunction 1‖≤
        U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
      calc
        _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)) := by gcongr
        _ = _ := by dsimp [U]; ring
    have hlow:=hl.trans hupper
    have hQp : 0<((q:ℝ)+1)^(ε/2):=Real.rpow_pos_of_pos hQ0 _
    have hexp : ((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by
      rw [←Real.rpow_add hQ0];congr 1;ring
    have hfinal : U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
        U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
      calc
        U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
            ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
          rw [mul_assoc c,hexp]
          dsimp [c]
          field_simp
        _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)) := by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
    exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
  · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
    intro q hq χ hχprim hχ hχ2 hqbig
    apply b1L hχ hχ2 hβ₀ hβ₀1
      (by dsimp [β₀]; linarith) hqbig
    intro x hx hz
    apply hex
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma b4L {ι : Type*} (S : Finset ι) (f : ι→ℝ)
    (hf : ∀ i∈S,0<f i) : ∃ c : ℝ,0<c∧∀ i∈S,c≤f i:=by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c,hc,hcb⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min c (f a),lt_min hc (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcb i hi)
lemma b3B (N : ℕ) :
    ∃ c : ℝ,0<c∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q≤N→χ≠1→c≤‖χ.LFunction 1‖:=by
  classical
  induction N with
  | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
  | succ N ih =>
    obtain ⟨c,hc,hcb⟩:=ih
    obtain ⟨d,hd,hdb⟩:=b4L
      ((Finset.univ : Finset (DirichletCharacter ℂ (N+1))).filter (·≠1))
      (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
        norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (z8.mp hχ).2))
    refine ⟨min c d,lt_min hc hd,?_⟩
    intro q _ χ hq hχ
    rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
    · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
    · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma b5n {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→χ≠1→χ^2=1→c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
  obtain ⟨c,Q₀,hc,hcb⟩:=b3S hε hε1
  obtain ⟨d,hd,hdb⟩:=b3B ⌈Q₀⌉₊
  refine ⟨min c d,lt_min hc hd,?_⟩
  intro q _ χ hχp hχ hχ2
  by_cases hq : Q₀≤(q:ℝ)+1
  · exact (z1 (min_le_left _ _) (zg (by positivity) _)).trans
      (hcb q χ hχp hχ hχ2 hq)
  · have hqn : q≤⌈Q₀⌉₊ := by
      have:=Nat.le_ceil Q₀
      have : (q:ℝ)≤(⌈Q₀⌉₊:ℝ) := by linarith
      exact_mod_cast this
    have hp : ((q:ℝ)+1)^(-ε)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by have := z6 (α:=ℝ) q; linarith) (by linarith)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
      ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma b47 {f : ℕ→ℂ} {q : ℕ} {D : ℝ} (hq : 0<q) (hD : 0≤D)
    (hp : ∀ n,f (q+n)=f n) (hz : ∑ n∈range q,f n=0)
    (hb : ∀ n,‖f n‖≤D) (N : ℕ) : ‖∑ n∈range N,f n‖≤q*D:=by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N<q
    · calc
        _≤∑ n∈range N,‖f n‖:=norm_sum_le _ _
        _≤∑ _n∈range N,D:=sum_le_sum (fun n _ => hb n)
        _ = N*D := by simp
        _ ≤ q*D := z1 (by exact_mod_cast hN.le) hD
    · have he : q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
noncomputable def b01 {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n∈range q,χ (n : ZMod q))/(q:ℂ)
lemma b0U {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖b01 χ‖≤1:=by
  rw [b01,norm_div,Complex.norm_natCast]
  apply (div_le_one (by exact_mod_cast NeZero.pos q : (0:ℝ)<q)).mpr
  calc
    _≤∑ n∈range q,‖χ (n : ZMod q)‖:=norm_sum_le _ _
    _≤∑ _n∈range q,(1:ℝ):=sum_le_sum (fun n _ => χ.norm_le_one _)
    _ = q := by simp
lemma b4M {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1) :
    b01 χ=0 := by simp [b01,b3f hχ]
lemma b0A {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t : ℝ} (ht : 1≤t) :
    ‖b2 (bc (fun n => χ (n : ZMod q))) (b01 χ) t‖≤2*q+3:=by
  let c:=b01 χ
  have hc : ‖c‖≤1:=b0U χ
  have hb (n : ℕ) : ‖χ (n : ZMod q)-c‖≤2 := (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q)])
  have hz : ∑ n∈range q,(χ (n : ZMod q)-c)=0:=by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    dsimp [c,b01]
    have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
    field_simp
    ring
  have hr := b47 (NeZero.pos q) (by norm_num : (0:ℝ)≤2)
    (f:=fun n => χ (n : ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
  have he : ∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c) =
      χ (0 : ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n : ZMod q)-c):=by
    rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊t⌋₊)]
    simp
    ring
  have ht0 : 0≤t := by linarith
  have hfloor : ‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht0))]
    have:=Nat.lt_floor_add_one t
    linarith
  have heq : b2 (bc (fun n => χ (n : ZMod q))) c t =
      (∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
    rw [he]
    simp only [b2,b0y,sum_sub_distrib,sum_const,Nat.card_Icc,
      Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  rw [heq]
  calc
    _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n : ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _≤(q:ℝ)*2+2+1:=by
      gcongr
      · simpa using hb 0
      · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
    _ = _ := by ring
lemma b1j {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    χ.LFunction s=bq (bc (fun n => χ (n : ZMod q))) (b01 χ) s+
      b01 χ/(s-1):=by
  rw [b0i (bp (fun n => χ.norm_le_one _))
    (by positivity : (0:ℝ)≤2*q+3) (fun t ht => b0A χ ht.le) hs,
    sub_add_cancel,b0j,←χ.LFunction_eq_LSeries hs]
lemma b0w {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,0<K∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ≠1 →
      ∀ s : ℂ,1-ε/2≤s.re→‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):=by
  obtain ⟨K,hK,h⟩:=b0k hε hε1
  refine ⟨K,hK,?_⟩
  intro q _ χ hχ s hs
  have he : bq (bc (fun n => χ (n : ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith : 0<s.re))] with z hz
    exact bV hχ hz
  rw [←he.deriv_eq]
  have hb:=h _ 0 (q+1) (bY _) (bp (fun n => χ.norm_le_one _))
    (by simp) (by positivity) (fun t _ => bI hχ t) s hs
  convert hb using 1
  congr 3
  ring
noncomputable def bE {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ→ℂ :=
  bq (bc (fun n => χ (n : ZMod q))) (b01 χ)
lemma b0V {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      (∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
        ‖bE χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
      (χ≠1→∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
        ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):=by
  obtain ⟨K₀,hK₀,h₀⟩:=bX hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=b0w hε hε1
  let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
  have hp₀ : 0≤K₀*8^(2*ε) := by positivity
  have hp₁ : 0≤K₁*4^(2*ε) := by positivity
  have hK : 1≤K := by dsimp [K]; linarith
  refine ⟨K,hK,?_⟩
  intro q _ χ t
  have hq : (0:ℝ)≤q:=z6 q
  have ht : 0≤|t|:=abs_nonneg t
  have hp : 0≤((q:ℝ)+2)*(|t|+2) := by positivity
  have he : 0≤2*ε := by positivity
  constructor
  · intro s hs hn
    have hb:=h₀ _ (b01 χ) (2*q+3) (bY _)
      (bp (fun n => χ.norm_le_one _)) (b0U χ)
      (by positivity) (fun t ht => b0A χ ht) s (by linarith)
    change ‖bE χ s‖≤_ at hb
    have hb' : (2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
    calc
      _≤K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
      _≤K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        z0 (Real.rpow_le_rpow (by positivity) hb' he) hK₀.le
      _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  · intro hχ s hs hn
    have hb := h₁ q χ hχ s (by linarith)
    have hb' : (q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
      nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
    calc
      _≤K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
      _≤K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
        z0 (Real.rpow_le_rpow (by positivity) hb' he) hK₁.le
      _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε) := by rw [Real.mul_rpow (by norm_num) hp]; ring
      _ ≤ _ := by gcongr; dsimp [K]; linarith
lemma b0W {f : ℂ→ℂ} {t D : ℝ} (hf : Differentiable ℂ f)
    (hb : ∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1≤z.re) (hw : 1≤w.re)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖:=by
  let S := {s : ℂ | 1≤s.re} ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hS : Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
      ⟨hw,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
      ⟨hz,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
end
lemma b2V {a D E : ℝ} (ha : 0≤a) (hD : 1≤D) (hE : 1≤E)
    (h : ∀ δ : ℝ,0<δ→δ≤1→1≤(2*D/δ)^3*(a+D*δ)^4*E) :
    1/(256*D^6*E)≤a:=by
  have hD0 : 0<D := by linarith
  have hE0 : 0<E := by linarith
  let δ:=1/(256*D^7*E)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδ1 : δ≤1:=by
    have hp : (1:ℝ)≤D^7:=one_le_pow₀ hD
    have hp' : (1:ℝ)≤D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
    dsimp [δ]
    apply (div_le_one (by positivity)).mpr
    linarith
  have he : 1/(256*D^6*E)=D*δ := by dsimp [δ]; field_simp
  rw [he]
  by_contra! han
  have hb : a+D*δ≤2*D*δ := by linarith
  have hh:=h δ hδ hδ1
  have hu : (2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E := by gcongr
  have hv : (2*D/δ)^3*(2*D*δ)^4*E=1/2 := by dsimp [δ]; field_simp; norm_num
  rw [hv] at hu
  linarith
open Complex Filter Topology Finset
lemma bx {δ t u : ℝ} (hδ : 0≤δ) (hδ1 : δ≤1) (hu : |u|≤2*|t|) :
    ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
  have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
  simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,Complex.add_im,
    Complex.one_im,Complex.mul_im,one_mul,zero_add] at h
  rw [abs_of_nonneg (by linarith : (0:ℝ)≤1+δ)] at h
  linarith [abs_nonneg t]
lemma bC {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1<s.re) :
    ‖χ.LFunction s‖≤‖bE χ s‖+1/‖s-1‖:=by
  rw [b1j χ hs]
  apply (norm_add_le _ _).trans
  dsimp [bE]
  apply add_le_add le_rfl
  rw [norm_div]
  exact zd (b0U χ) (norm_nonneg _)
lemma b27 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {s : ℂ} (hs : 0<s.re) : bE χ s=χ.LFunction s:=by
  rw [bE,b4M hχ,bV hχ hs]
lemma b3k {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P : ℝ} (hc : 0<c) (_hc1 : c≤1) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
      ‖bE ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤K*P)
    (hsi : χ^2=1→c/P≤‖χ.LFunction 1‖) :
    min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  have hhc : 0<K+K/c := by positivity
  have hKP : 1≤K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
    simpa using bx (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
  have hn1 : ‖(1:ℂ)‖+2≤4*(|t|+2) := by norm_num; linarith [abs_nonneg t]
  by_cases hsmall : χ^2=1∧|t|≤c/(2*K*P^2)
  · have hdiff:=b0W (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
    have hnorm : ‖(1:ℂ)-(1+I*t)‖=|t|:=by
      rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    rw [hnorm] at hdiff
    have hdiff' : ‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):=by
      calc
        _≤K*P*|t|:=hdiff
        _ ≤ K*P*(c/(2*K*P^2)) := z0 hsmall.2 (by positivity)
        _ = _ := by field_simp
    have hval : c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
      have htri:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
      rw [sub_add_cancel] at htri
      have he : c/P=2*(c/(2*P)) := by ring
      have hsi':=hsi hsmall.1
      rw [he] at hsi'
      linarith
    have hP8 : P≤P^8 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
    calc
      _ ≤ (c/2)/P^8 := zd (min_le_left _ _) (by positivity)
      _ ≤ (c/2)/P := ze (by positivity) hP0 hP8
      _ = c/(2*P) := by ring
      _≤_:=hval
  · have hLo : 1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
      apply b2V (norm_nonneg _) hKP
        (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
      intro δ hδ hδ1
      have hrδ : ((1:ℂ)+δ+I*t).re=1+δ := by simp
      have hrδ2 : ((1:ℂ)+δ+2*I*t).re=1+δ := by simp
      have hnδ := bx hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
      have hnδ2 : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          bx hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
        have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by
          simpa using bx hδ.le hδ1 (t:=t) (u:=0) (by simp)
        have hreg := hr (1:DirichletCharacter ℂ q) (1+δ) (by simp; linarith) hn
        have hp:=bC (1:DirichletCharacter ℂ q)
          (s:=1+δ) (by simp; linarith)
        have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hp
        change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ q) (1+δ)‖≤_
        apply (hp.trans (add_le_add hreg le_rfl)).trans
        apply (le_div_iff₀ hδ).mpr
        have hd : (K*P)*δ≤K*P := mul_le_of_le_one_right (by positivity) hδ1
        field_simp
        nlinarith
      have hLχ : ‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
        have hl:=b0W (DirichletCharacter.differentiable_LFunction hχ) hd
          (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
        have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
          rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
        rw [hden] at hl
        have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
        rw [sub_add_cancel] at ht
        linarith
      have hL2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
        by_cases hχ2 : χ^2=1
        · have ht : c/(2*K*P^2)< |t|:=lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
          have ht0 : 0< |t| := (by positivity : 0<c/(2*K*P^2)).trans ht
          have hp := bC (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
          have hn : 2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
            have h:=Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
            simpa [abs_mul] using h
          have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:=by
            apply (ze zero_le_one (by positivity : 0<2*|t|) hn).trans
            apply (div_le_iff₀ (by positivity : 0<2*|t|)).mpr
            have ht' := (div_lt_iff₀ (by positivity : 0<2*K*P^2)).mp ht
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          have hP2 : P≤P^2 := by nlinarith
          have h:=hp.trans (add_le_add hreg hfrac)
          apply h.trans
          calc
            K*P+K*P^2/c≤K*P^2+K*P^2/c:=add_le_add (z0 hP2 hK0.le) le_rfl
            _ = _ := by ring
        · have hreg := hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
          rw [b27 hχ2 (by rw [hrδ2]; linarith)] at hreg
          have hP2 : P≤P^2 := by nlinarith
          exact hreg.trans (by nlinarith [z0 hP2 hK0.le,div_pos hK0 hc])
      have hprod:=χ.norm_LFunction_product_ge_one hδ t
      simp only [norm_mul,norm_pow] at hprod
      exact hprod.trans (by gcongr)
    calc
      _ ≤ (1/(256*K^6*(K+K/c)))/P^8 := zd (min_le_right _ _) (by positivity)
      _ = 1/(256*(K*P)^6*((K+K/c)*P^2)) := by field_simp
      _≤_:=hLo
lemma b4j {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→χ≠1→∀ t : ℝ,
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
  obtain ⟨K,hK,hgrowth⟩ := b0V (by linarith : 0<ε/16) (by linarith : ε/16≤1/2)
  obtain ⟨c₀,hc₀,hsiegel⟩ := b5n (by linarith : 0<ε/8) (by linarith : ε/8≤1)
  let c:=min c₀ 1
  have hc : 0<c:=lt_min hc₀ zero_lt_one
  have hc1 : c≤1:=min_le_right _ _
  let d:=min (c/2) (1/(256*K^6*(K+K/c)))
  have hK0 : 0<K := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  intro q _ χ hχp hχ t
  let X : ℝ:=((q:ℝ)+2)*(|t|+2)
  let P : ℝ:=X^(ε/8)
  have hX : 1≤X := by dsimp [X]; nlinarith [z6 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/16)=ε/8 := by ring
  have hsi : χ^2=1→c/P≤‖χ.LFunction 1‖:=by
    intro hχ2
    have hq : (q:ℝ)+1≤X := by dsimp [X]; nlinarith [z6 (α:=ℝ) q,abs_nonneg t]
    calc
      c/P = c*X^(-(ε/8)) := by rw [Real.rpow_neg hX0.le]; rfl
      _≤c₀*((q:ℝ)+1)^(-(ε/8)):=by
        apply mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
          (zg hX0.le _) hc₀.le
      _≤_:=hsiegel q χ hχp hχ hχ2
  have hh:=b3k hχ hc hc1 hK hP
    (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
  have hP8 : P^8=X^ε:=by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le]
    congr 1
    norm_num
  change d/P^8≤_ at hh
  rw [hP8] at hh
  change d*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma b1F {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t K P δ : ℝ} (hK : 1≤K) (hP : 1≤P) (hδ : 0<δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
      ‖bE ψ s‖≤K*P) :
    δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
  have hKP : 1≤K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hKP0 : 0<K*P := by linarith
  have hb (ψ : DirichletCharacter ℂ q) (u : ℝ) (hu : |u|≤2*|t|) :
      ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
    have hp := bC ψ (s:=1+δ+I*u) (by simp; linarith)
    have hn : δ≤‖(1:ℂ)+δ+I*u-1‖:=by
      simpa using Complex.re_le_norm ((1:ℂ)+δ+I*u-1)
    have hreg := hr ψ (1+δ+I*u) (by simp; linarith) (bx hδ.le hδ1 hu)
    have hfrac:=ze zero_le_one hδ hn
    apply (hp.trans (add_le_add hreg hfrac)).trans
    apply (le_div_iff₀ hδ).mpr
    have hd:=mul_le_of_le_one_right hKP0.le hδ1
    have he : (K*P+1/δ)*δ=K*P*δ+1 := by field_simp
    rw [he]
    nlinarith
  have h0 : ‖DirichletCharacter.LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by
    simpa using hb (1:DirichletCharacter ℂ q) 0 (by simp)
  have h2 : ‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
    simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
  have hh:=χ.norm_LFunction_product_ge_one hδ t
  simp only [norm_mul,norm_pow] at hh
  have hu : 1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ) := hh.trans (by gcongr)
  have hp : (1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4 := by convert hu using 1 <;> ring
  have hv := le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ)≠0) (by positivity) hp
  apply (div_le_iff₀ (by positivity : 0<2*K*P)).mpr
  have he : (2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ := by ring
  rw [he] at hv
  simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma b3b {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ≠1) {t c K P δ : ℝ} (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ q,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
      ‖bE ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤K*P)
    (hl : c/P≤‖χ.LFunction (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
      simpa using bx (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := bx hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hdif:=b0W (DirichletCharacter.differentiable_LFunction hχ) hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):=by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := z0 hnear (by positivity)
        _ = _ := by field_simp
    have htri:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply ze hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2:=one_le_pow₀ hK
    nlinarith [z0 hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    apply le_trans ?_ (b1F χ hK hP hδ0 hδ1 hr)
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := zd (le_of_not_ge hnear) (by positivity)
lemma b48 {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→χ≠1→∀ σ t : ℝ,1≤σ→σ≤2 →
        c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
  obtain ⟨K,hK,hg⟩ := b0V (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := b4j (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ:=((q:ℝ)+2)*(|t|+2)
  let P : ℝ:=X^(ε/3)
  have hX : 1≤X := by dsimp [X]; nlinarith [z6 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖χ.LFunction (1+I*t)‖:=by
    have hh:=hl q χ hχp hχ t
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := b3b hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
    (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma b3C {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K∧∀ s : ℂ,1-ε/2≤s.re →
      ‖br s‖≤K*(‖s‖+2)^(2*ε) ∧
      ‖deriv br s‖≤K*(‖s‖+2)^(2*ε):=by
  obtain ⟨K₀,hK₀,h₀⟩:=bX hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=b0k hε hε1
  let K:=1+(K₀+K₁)*2^(2*ε)
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro s hs
  have hb₀ := h₀ _ 1 1 (bY _) (bp (by simp))
    (by simp) zero_le_one (fun t ht => bU ht) s (by linarith)
  have hb₁ := h₁ _ 1 1 (bY _) (bp (by simp))
    (by simp) zero_le_one (fun t ht => bU ht) s hs
  change ‖br s‖≤_ at hb₀
  change ‖deriv br s‖≤_ at hb₁
  norm_num only [one_add_one_eq_two] at hb₀ hb₁
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
  constructor
  · apply hb₀.trans
    have hc : K₀*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := z1 hc (by positivity)
  · apply hb₁.trans
    have hc : K₁*2^(2*ε) ≤ K := by dsimp [K]; nlinarith [Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (2*ε)]
    calc
      _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε) := by ring
      _ ≤ _ := z1 hc (by positivity)
lemma b4N {s : ℂ} (hs : 0<s.re) (hs1 : s≠1) :
    deriv riemannZeta s=deriv br s-1/(s-1)^2:=by
  have he : riemannZeta =ᶠ[𝓝 s] fun z => br z+1/(z-1):=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
      eventually_ne_nhds hs1] with z hz hz1
    rw [b3y hz hz1,sub_add_cancel]
  rw [he.deriv_eq]
  have hd:=(hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
  have hh:=(b05 hs).hasDerivAt.add hd
  simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma b11 {f : ℂ→ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ,1≤s.re→s.im=t→DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ,1≤s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤D)
    {z w : ℂ} (hz : 1≤z.re) (hw : 1≤w.re) (hzt : z.im=t) (hwt : w.im=t)
    (hzn : ‖z‖+2≤4*(|t|+2)) (hwn : ‖w‖+2≤4*(|t|+2)) :
    ‖f z-f w‖≤D*‖z-w‖:=by
  let S:=({s : ℂ | 1≤s.re} ∩ {s : ℂ | s.im=t}) ∩ Metric.closedBall 0 (4*(|t|+2)-2)
  have hi : Convex ℝ {s : ℂ | s.im=t}:=convex_hyperplane (.mk Complex.add_im Complex.smul_im) t
  have hS : Convex ℝ S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
  apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
    ⟨⟨hw,hwt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
    ⟨⟨hz,hzt⟩,by simp [Metric.mem_closedBall,dist_zero_right]; linarith⟩
  intro s hs
  exact hb s hs.1.1 hs.1.2 (by have := hs.2; simp only [Metric.mem_closedBall,dist_zero_right] at this; linarith)
lemma b2h {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1/2) :
    ∃ K : ℝ,1≤K∧∀ t : ℝ,1≤|t| →
      (∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
        ‖bE ψ s‖≤K*(|t|+2)^(2*ε)) ∧
      (∀ s : ℂ,1≤s.re→s.im=t→‖s‖+2≤4*(|t|+2) →
        ‖deriv riemannZeta s‖≤K*(|t|+2)^(2*ε)):=by
  obtain ⟨K₀,hK₀,h₀⟩:=b0V hε hε1
  obtain ⟨K₁,hK₁,h₁⟩:=b3C hε hε1
  let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
  have hK₀' : 0 < K₀ := by linarith
  have hK₁' : 0 < K₁ := by linarith
  have hK : 1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
  refine ⟨K,hK,?_⟩
  intro t ht
  have hP : 1 ≤ (|t|+2)^(2*ε) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  constructor
  · intro ψ s hs hn
    have hb:=(h₀ 1 ψ t).1 s hs hn
    norm_num only [Nat.cast_one,show (1:ℝ)+2=3 by norm_num] at hb
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply hb.trans
    have hc : K₀*3^(2*ε) ≤ K := by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
    convert z1 hc (by positivity : 0 ≤ (|t|+2)^(2*ε)) using 1
    ring
  · intro s hs him hn
    have hs1 : s≠1 := by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
    have hd := (h₁ s (by linarith)).2
    have hden : 1≤‖s-1‖:=by
      have h:=Complex.abs_im_le_norm (s-1)
      simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
      exact ht.trans h
    have hfrac : ‖(1:ℂ)/(s-1)^2‖≤1:=by
      simp only [norm_div,norm_one,norm_pow]
      exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
    rw [b4N (by linarith) hs1]
    apply (norm_sub_le _ _).trans
    have hnorm := Real.rpow_le_rpow (by positivity : 0 ≤ ‖s‖+2) hn (by positivity : 0 ≤ 2*ε)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hnorm
    have hc : K₁*4^(2*ε)+1 ≤ K := by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
    calc
      _≤K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd hfrac
      _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε) := by nlinarith
      _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε) := by ring
      _ ≤ _ := z1 hc (by positivity)
lemma b49 {t K P : ℝ} (ht : 1≤|t|) (hK : 1≤K) (hP : 1≤P)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
      ‖bE ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1≤s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv riemannZeta s‖≤K*P) :
    (1/(512*K^7))/P^7≤‖riemannZeta (1+I*t)‖:=by
  have hK0 : 0 < K := by linarith
  have hP0 : 0 < P := by linarith
  have hKP : 1≤K*P:=one_le_mul_of_one_le_of_one_le hK hP
  have hh : 1/(256*(K*P)^6*(2*K*P))≤‖riemannZeta (1+I*t)‖:=by
    apply b2V (norm_nonneg _) hKP (by linarith)
    intro δ hδ hδ1
    have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
      simpa using bx (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := bx hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hL0 : ‖DirichletCharacter.LFunctionTrivChar 1 (1+δ)‖≤2*(K*P)/δ:=by
      have hn : ‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by
        simpa using bx hδ.le hδ1 (t:=t) (u:=0) (by simp)
      have hreg := hr 1 (1+δ) (by simp; linarith) hn
      have hp:=bC (1:DirichletCharacter ℂ 1)
        (s:=1+δ) (by simp; linarith)
      have hden : ‖(1:ℂ)+δ-1‖=δ := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hp
      change ‖DirichletCharacter.LFunction (1:DirichletCharacter ℂ 1) (1+δ)‖≤_
      apply (hp.trans (add_le_add hreg le_rfl)).trans
      apply (le_div_iff₀ hδ).mpr
      have hd := mul_le_of_le_one_right (by positivity : 0 ≤ K*P) hδ1
      field_simp
      nlinarith
    have hL1 : ‖riemannZeta (1+δ+I*t)‖≤‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
      have hf (s : ℂ) (_hs : 1≤s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s:=by
        apply differentiableAt_riemannZeta
        intro hs
        simp [hs] at him
        rw [←him] at ht
        norm_num at ht
      have hl:=b11 hf hd (z:=1+δ+I*t) (w:=1+I*t)
        (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
      have hden : ‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
        rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
      rw [hden] at hl
      have hh:=norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
      rw [sub_add_cancel] at hh
      linarith
    have hL2 : ‖riemannZeta (1+δ+2*I*t)‖≤2*K*P:=by
      have hn : ‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
        simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
          bx hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
      have hp:=bC (1:DirichletCharacter ℂ 1)
        (s:=1+δ+2*I*t) (by simp; linarith)
      rw [DirichletCharacter.LFunction_modOne_eq] at hp
      have hreg := hr 1 (1+δ+2*I*t) (by simp; linarith) hn
      have hden : 1≤‖(1:ℂ)+δ+2*I*t-1‖:=by
        have hb:=Complex.abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
        simp [abs_mul] at hb
        linarith
      have hfrac : 1/‖(1:ℂ)+δ+2*I*t-1‖≤1:=div_le_one_of_le₀ hden (norm_nonneg _)
      linarith
    have hprod:=(1:DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hδ t
    simp only [one_pow,DirichletCharacter.LFunction_modOne_eq,norm_mul,norm_pow] at hprod
    have hL0' : ‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by
      simpa only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq] using hL0
    exact hprod.trans (by gcongr)
  convert hh using 1
  field_simp
  ring
lemma b4X {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ t : ℝ,1≤|t| →
      c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:=by
  obtain ⟨K,hK,hg⟩ := b2h (by linarith : 0 < ε/14) (by linarith : ε/14 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨1/(512*K^7),by positivity,?_⟩
  intro t ht
  let P : ℝ:=(|t|+2)^(ε/7)
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
  have he : 2*(ε/14)=ε/7 := by ring
  have hh:=b49 ht hK hP
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
  have hP7 : P^7=(|t|+2)^ε:=by
    dsimp [P]
    rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ |t|+2)]
    congr 1
    norm_num
  rw [hP7] at hh
  simpa only [Real.rpow_neg (by positivity : 0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma b3T {t c K P δ : ℝ} (ht : 1≤|t|) (hc : 0<c) (hK : 1≤K) (hP : 1≤P)
    (hδ : 0≤δ) (hδ1 : δ≤1)
    (hr : ∀ ψ : DirichletCharacter ℂ 1,∀ s : ℂ,1≤s.re→‖s‖+2≤4*(|t|+2) →
      ‖bE ψ s‖≤K*P)
    (hd : ∀ s : ℂ,1≤s.re→s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv riemannZeta s‖≤K*P)
    (hl : c/P≤‖riemannZeta (1+I*t)‖) :
    (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
  have hK0 : 0<K := by linarith
  have hP0 : 0<P := by linarith
  by_cases hnear : δ≤c/(2*K*P^2)
  · have hn0 : ‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
      simpa using bx (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
    have hnδ := bx hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
    have hf (s : ℂ) (_hs : 1≤s.re) (him : s.im=t) : DifferentiableAt ℂ riemannZeta s:=by
      apply differentiableAt_riemannZeta
      intro hs
      simp [hs] at him
      rw [←him] at ht
      norm_num at ht
    have hdif:=b11 hf hd
      (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
    have hnorm : ‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
      rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
    rw [hnorm] at hdif
    have hdb : ‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):=by
      apply hdif.trans
      calc
        K*P*δ ≤ K*P*(c/(2*K*P^2)) := z0 hnear (by positivity)
        _ = _ := by field_simp
    have htri:=norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
    rw [sub_add_cancel] at htri
    have hva : c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
      have he : c/P=2*(c/(2*P)) := by ring
      rw [he] at hl
      linarith
    apply le_trans ?_ hva
    rw [div_div]
    apply ze hc.le (by positivity)
    have hP3 : P≤P^3 := by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
    have hK2 : 1≤K^2:=one_le_pow₀ hK
    nlinarith [z0 hP3 (show (0:ℝ)≤4*K^2 by positivity)]
  · have hδ0 : 0<δ := (by positivity : 0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
    have hInt:=b1F (1:DirichletCharacter ℂ 1) hK hP hδ0 hδ1 hr
    rw [DirichletCharacter.LFunction_modOne_eq] at hInt
    apply le_trans ?_ hInt
    calc
      (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P) := by field_simp; norm_num
      _ ≤ δ/(2*K*P) := zd (le_of_not_ge hnear) (by positivity)
lemma b4O {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ σ t : ℝ,1≤σ→σ≤2→1≤|t| →
        c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
  obtain ⟨K,hK,hg⟩ := b2h (by linarith : 0<ε/6) (by linarith : ε/6≤1/2)
  obtain ⟨c,hc,hl⟩ := b4X (by linarith : 0<ε/3) (by linarith : ε/3≤1)
  have hK0 : 0<K := by linarith
  refine ⟨c/(4*K^2),by positivity,?_⟩
  intro σ t hσ hσ2 ht
  let X : ℝ:=(|t|+2)
  let P : ℝ:=X^(ε/3)
  have hX : 1≤X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0<X := by linarith
  have hP : 1≤P := Real.one_le_rpow hX (by positivity)
  have he : 2*(ε/6)=ε/3 := by ring
  have hl' : c/P≤‖riemannZeta (1+I*t)‖:=by
    have hh:=hl t ht
    change c*X^(-(ε/3))≤_ at hh
    change c/X^(ε/3)≤_
    simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hh
  have hb := b3T ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
    (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
    (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
  have hP3 : P^3=X^ε := by dsimp [P]; rw [←Real.rpow_mul_natCast hX0.le]; congr 1; norm_num
  rw [hP3] at hb
  have hs : (1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t := by push_cast; ring
  rw [hs] at hb
  change (c/(4*K^2))*X^(-ε)≤_
  simpa only [Real.rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma b3D {s : ℂ} (hs : 0<s.re) :
    deriv (b9 (1:DirichletCharacter ℂ 1)) s=br s+(s-1)*deriv br s:=by
  have he : b9 (1:DirichletCharacter ℂ 1) =ᶠ[𝓝 s] (fun z => (z-1)*br z+1):=by
    filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
    simpa only [b9,ite_true] using b3x hz
  have hh:=(((hasDerivAt_id s).sub_const 1).mul (b05 hs).hasDerivAt).add_const 1
  rw [he.deriv_eq]
  simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma b4u {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ K : ℝ,0<K∧∀ s : ℂ,1-ε/4≤s.re →
      ‖deriv (b9 (1:DirichletCharacter ℂ 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:=by
  obtain ⟨K,hK,hb⟩ := b3C (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  have hK0 : 0 < K := by linarith
  refine ⟨K,hK0,?_⟩
  intro s hs
  obtain ⟨hl,hd⟩ := hb s (by linarith)
  rw [show 2*(ε/2)=ε by ring] at hl hd
  rw [b3D (by linarith)]
  have hn : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  calc
    _≤‖br s‖+‖s-1‖*‖deriv br s‖:=by
      apply (norm_add_le _ _).trans_eq
      rw [norm_mul]
    _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε) := by gcongr
    _ = _ := by ring
lemma b4P {ε : ℝ} (hε : 0<ε) (hε1 : ε≤1) :
    ∃ c : ℝ,0<c∧∀ σ t : ℝ,1≤σ→σ≤2 →
      c*(|t|+2)/((|t|+2)^ε)≤‖b9 (1:DirichletCharacter ℂ 1) (σ+I*t)‖:=by
  obtain ⟨c₀,hc₀,hl⟩:=b4O hε hε1
  let F:=b9 (1:DirichletCharacter ℂ 1)
  let S : Set ℂ:=(fun p : ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hmem (z : ℂ) : z∈S ↔ 1≤z.re∧z.re≤2∧|z.im|≤1:=by
    constructor
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      simpa [abs_le,and_assoc] using And.intro hu hv
    · rintro ⟨h₁,h₂,h₃⟩
      refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
      simpa only [mul_comm] using Complex.re_add_im z
  have hc : ContinuousOn (fun z => (F z)⁻¹) S:=by
    intro z hz
    exact (((b0m 1).continuous.continuousAt).inv₀
      (b1c 1 ((hmem z).mp hz).1)).continuousWithinAt
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
  let D:=max M 1
  have hD : 0<D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c:=min (c₀/3) (1/(3*D))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro σ t hσ hσ2
  let z : ℂ:=(σ:ℂ)+I*t
  have hz : 1 ≤ z.re := by simpa [z] using hσ
  have hT : 1 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hP : 1≤(|t|+2)^ε:=Real.one_le_rpow hT hε.le
  by_cases ht : 1≤|t|
  · have hz1 : z≠1 := by intro hh; have hi := congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
    have he : F z=(z-1)*riemannZeta z:=by
      simp only [F,b9,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz1,
        DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq]
    have hnorm : (|t|+2)/3≤‖z-1‖:=by
      have hi:=Complex.abs_im_le_norm (z-1)
      simp [z] at hi
      linarith
    have hlow:=hl σ t hσ hσ2 ht
    rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2),←div_eq_mul_inv] at hlow
    change c*(|t|+2)/( |t|+2)^ε≤‖F z‖
    rw [he,norm_mul]
    calc
      _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=zd
        (z1 (min_le_left _ _) (by positivity)) (by positivity)
      _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε) := by ring
      _ ≤ _ := mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
  · have ht1 : |t|≤1:=le_of_not_ge ht
    have hzS : z∈S := (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
    have hb:=(hM z hzS).trans (le_max_left M 1)
    have hn : 0<‖F z‖:=norm_pos_iff.mpr (b1c 1 hz)
    rw [norm_inv,inv_eq_one_div] at hb
    have hlow : 1/D≤‖F z‖:=by
      apply (div_le_iff₀ hD).mpr
      have hh:=(div_le_iff₀ hn).mp hb
      nlinarith
    change c*(|t|+2)/(|t|+2)^ε≤‖F z‖
    apply le_trans ?_ hlow
    calc
      _ ≤ c*(|t|+2) := div_le_self (by positivity) hP
      _ ≤ (1/(3*D))*3 := mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
      _ = 1/D := by ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
noncomputable def bN (f : ℂ→ℂ) (s : ℂ) : ℂ:=(-deriv f s / f s)/(s*(s+1))
lemma b2i {z w : ℂ} {r : ℝ} (hz : 1≤z.re) (hr : r≤1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre:=Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hw0 : w≠0 := by intro h; simp [h] at hwre; norm_num at hwre
  have hw1 : w+1≠0:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    linarith
  have hna : 3/4≤‖w‖:=hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4≤‖w+1‖:=by
    have h:=Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im|≤‖w‖+r:=by
    have ht:=norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im|≤‖w+1‖+r:=by
    have ht:=norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi:=Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  have ha' : |z.im|+2 ≤ 4*‖w‖ := by linarith
  have hb' : |z.im|+2 ≤ 4*‖w+1‖ := by linarith
  refine ⟨hw0,hw1,?_⟩
  have hp := mul_le_mul ha' hb' (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith
lemma b5u {f : ℂ→ℂ} {z : ℂ} {r m M : ℝ}
    (hr : 0<r) (hr1 : r≤1/4) (hm : 0<m) (hM : 0≤M) (hz : 1≤z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖≤M)
    (hl : m≤‖f z‖) (hMr : M*r≤m/2) :
    (∀ w∈Metric.closedBall z r,f w≠0) ∧
      DiffContOnCl ℂ (bN f) (Metric.ball z r) ∧
      ∀ w∈Metric.closedBall z r,‖bN f w‖≤(32*M/m)/(|z.im|+2)^2:=by
  have hmem : z∈Metric.closedBall z r:=Metric.mem_closedBall_self hr.le
  have hlo (w : ℂ) (hw : w∈Metric.closedBall z r) : m/2≤‖f w‖:=by
    have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
    have hdist : ‖z-w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
    have hd':=hd.trans (z0 hdist hM)
    have ht:=norm_add_le (f z-f w) (f w)
    rw [sub_add_cancel] at ht
    linarith
  have hne (w : ℂ) (hw : w∈Metric.closedBall z r) : f w≠0:=by
    exact norm_pos_iff.mp ((by positivity : 0 < m/2).trans_le (hlo w hw))
  refine ⟨hne,?_,?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro w hw
    obtain ⟨hw0,hw1,_⟩:=b2i hz hr1 hw
    exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
  · intro w hw
    obtain ⟨hw0,hw1,hden⟩:=b2i hz hr1 hw
    have hnorm : 0<‖w‖*‖w+1‖:=mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hb₀ : ‖deriv f w‖/‖f w‖≤2*M/m:=by
      apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < m/2) (hlo w hw)).trans_eq
      ring
    have hb₁ : 1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      nlinarith
    simp only [bN,norm_div,norm_neg,norm_mul]
    calc
      _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)) := by ring
      _  ≤  (2*M/m)*(16/(|z.im|+2)^2) := mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
      _ = _ := by ring
lemma b3c {f : ℂ→ℂ} {z : ℂ} {r m M : ℝ}
    (n : ℕ) (hr : 0<r) (hr1 : r≤1/4) (hm : 0<m) (hM : 0≤M) (hz : 1≤z.re)
    (hf : ∀ w∈Metric.closedBall z r,AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z r,‖deriv f w‖≤M)
    (hl : m≤‖f z‖) (hMr : M*r≤m/2) :
    ‖iteratedDeriv n (bN f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
  have hh:=b5u hr hr1 hm hM hz hf hb hl hMr
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
    (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma b2W {f : ℂ→ℂ} {z : ℂ} {P W c K d : ℝ} (n : ℕ)
    (hP : 1≤P) (hW : 0<W) (hc : 0<c) (hK : 0<K) (hd : 0<d)
    (hd1 : d≤1/4) (hKd : K*d≤c/2) (hz : 1≤z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2),AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2),‖deriv f w‖≤K*W*P)
    (hl : c*W/P≤‖f z‖) :
    ‖iteratedDeriv n (bN f) z‖ ≤
      ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
  have hP0 : 0 < P := by linarith
  have hr1 : d/P^2≤1/4:=by
    apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
  have hMr : (K*W*P)*(d/P^2)≤(c*W/P)/2:=by
    calc
      _ = (K*d)*W/P := by field_simp
      _≤(c/2)*W/P:=zd (z1 hKd hW.le) hP0.le
      _ = _ := by ring
  have hh := b3c n (by positivity : 0 < d/P^2) hr1
    (by positivity : 0 < c*W/P) (by positivity : 0 ≤ K*W*P) hz hf hb hl hMr
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp
lemma b3g {σ t d P η : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2)
    (hP : 1≤P) (hd : 0≤d) (hd1 : d≤1/4) (hdη : d≤η/4)
    {w : ℂ} (hw : w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2)) :
    1-η/4≤w.re∧‖w‖+2≤3*(|t|+2):=by
  have hr : d/P^2≤d:=div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖≤d/P^2:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre:=Complex.re_le_norm (((σ:ℂ)+I*t)-w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm:=norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz:=Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  constructor <;> linarith [abs_nonneg t]
lemma b3l (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→χ≠1→∀ σ t : ℝ,1≤σ→σ≤2 →
        ‖iteratedDeriv n (bN χ.LFunction) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
  let ε : ℝ:=1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε≤1:=by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩:=b48 hε hε1
  obtain ⟨K₀,hK₀,hb⟩ := b0w (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ 1/2)
  let K:=K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d:=min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hdε : d≤ε/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d≤c/2:=by
    have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d≤c/(2*K) at h
    have hh:=z0 h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D:=(n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro q _ χ hχp hχ σ t hσ hσ2
  let X : ℝ:=((q:ℝ)+2)*(|t|+2)
  let P : ℝ:=X^ε
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [z6 (α:=ℝ) q,abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1≤P:=Real.one_le_rpow hX hε.le
  have hlow : c*1/P≤‖χ.LFunction (σ+I*t)‖:=by
    have h:=hl q χ hχp hχ σ t hσ hσ2
    change c*X^(-ε)≤_ at h
    simpa only [mul_one,Real.rpow_neg hX0.le,div_eq_mul_inv] using h
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:=by
    intro w hw
    obtain ⟨hre,hnorm⟩:=b3g hσ hσ2 hP hd.le hd1 hdε hw
    have h := hb q χ hχ w (by linarith)
    rw [show 2*(ε/2)=ε by ring] at h
    have hn : ((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
      dsimp [X]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
    calc
      _≤K₀*((q+2)*(‖w‖+2))^ε:=h
      _ ≤ K₀*(3*X)^ε := z0 (Real.rpow_le_rpow (by positivity) hn hε.le) hK₀.le
      _ = K*1*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
  have hh := b2W n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2:=by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ):=by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (bN χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
noncomputable def bv : ℝ→ℂ:=(Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma b0s {s : ℂ} (hs : 0<s.re) :
    HasMellin bv s (1/(s*(s+1))):=by
  have h₀:=hasMellin_one_Ioc hs
  have h₁ := hasMellin_cpow_Ioc 1 (by simp; linarith : 0<s.re+(1:ℂ).re)
  have hh:=hasMellin_sub h₀.1 h₁.1
  rw [h₀.2,h₁.2] at hh
  have he : (fun t : ℝ => (Ioc 0 1).indicator (fun _ : ℝ => (1:ℂ)) t-
      (Ioc 0 1).indicator (fun t : ℝ => (t:ℂ)^(1:ℂ)) t)=bv:=by
    ext t
    by_cases ht : t∈Ioc (0:ℝ) 1 <;> simp [bv,ht]
  rw [he] at hh
  have hs0 : s≠0 := by intro h; simp [h] at hs
  have hs1 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have heval : 1/s-1/(s+1)=1/(s*(s+1)) := by field_simp; ring
  rwa [heval] at hh
lemma b3E {x : ℝ} (hx : 0<x) : bv x=(max (1-x) 0:ℝ):=by
  by_cases hx1 : x≤1
  · simp [bv,Set.mem_Ioc,hx,hx1]
  · simp [bv,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith : 1-x≤(0:ℝ))]
lemma b0z {x : ℝ} (hx : 0<x) : ContinuousAt bv x:=by
  have he : bv =ᶠ[𝓝 x] (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)):=by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact b3E hy
  exact (show ContinuousAt (fun x : ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma b4v {s : ℂ} (hs : 1≤ s.re) :
    ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
  have ha : 1≤‖s‖:=hs.trans (Complex.re_le_norm s)
  have hb : 1≤‖s+1‖ := by have h := Complex.re_le_norm (s+1); simp at h; linarith
  have hai : |s.im|≤‖s‖:=Complex.abs_im_le_norm s
  have hbi : |s.im|≤‖s+1‖ := by simpa using Complex.abs_im_le_norm (s+1)
  have hp : 1≤‖s‖*‖s+1‖:=one_le_mul_of_one_le_of_one_le ha hb
  have hpi : s.im^2≤‖s‖*‖s+1‖:=by
    simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
  rw [norm_div,norm_one,norm_mul]
  apply (div_le_div_iff₀ (by positivity : 0<‖s‖*‖s+1‖) (by positivity : 0<1+s.im^2)).mpr
  nlinarith
lemma b02 {σ : ℝ} (hσ : 1≤σ) :
    VerticalIntegrable (fun s : ℂ => 1/(s*(s+1))) σ:=by
  have hne (t : ℝ) : (σ:ℂ)+(t:ℂ)*I≠0:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    linarith
  have hne1 (t : ℝ) : (σ:ℂ)+(t:ℂ)*I+1≠0:=by
    intro h
    have:=congrArg Complex.re h
    simp at this
    linarith
  have hm : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
    apply Continuous.div continuous_const (by fun_prop)
    intro t
    exact mul_ne_zero (hne t) (hne1 t)
  apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [] with t
  have hb := b4v (s:=(σ:ℂ)+t*I) (by simpa using hσ)
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,mul_zero,
    Complex.ofReal_re,Complex.I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma b4Q {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x) :
    mellinInv σ (fun s : ℂ => 1/(s*(s+1))) x=bv x:=by
  have hσ0 : (0:ℝ)<σ := by linarith
  have hm (t : ℝ) : mellin bv (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
    (b0s (by simpa using hσ0)).2
  have hF : VerticalIntegrable (mellin bv) σ:=by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact b02 hσ
  rw [←mellinInv_mellin_eq σ bv hx (b0s (by simpa using hσ0)).1 hF
    (b0z hx)]
  simp only [mellinInv,hm]
open Complex Filter Topology
lemma b4a (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ σ t : ℝ,1≤σ→σ≤2 →
        ‖iteratedDeriv n (bN (b9 (1:DirichletCharacter ℂ 1))) (σ+I*t)‖ ≤
          D*(|t|+2)^(-(3/2:ℝ)):=by
  let ε : ℝ:=1/(4*(n+1:ℕ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε≤1:=by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < 4*((n+1:ℕ):ℝ))).mpr
    have hn : (1:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c,hc,hl⟩:=b4P hε hε1
  obtain ⟨K₀,hK₀,hb⟩:=b4u hε hε1
  let K:=3*K₀*3^ε
  have hK : 0 < K := by dsimp [K]; positivity
  let d:=min (min (1/4) (ε/4)) (c/(2*K))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
  have hdε : d≤ε/4:=(min_le_left _ _).trans (min_le_right _ _)
  have hKd : K*d≤c/2:=by
    have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
    change d≤c/(2*K) at h
    have hh:=z0 h hK.le
    have he : K*(c/(2*K))=c/2 := by field_simp
    rwa [he] at hh
  let D:=(n.factorial:ℝ)*(32*K/c)/d^n
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro σ t hσ hσ2
  let X : ℝ:=(|t|+2)
  let P : ℝ:=X^ε
  have hX : 1 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
  have hX0 : 0 < X := by linarith
  have hP : 1≤P:=Real.one_le_rpow hX hε.le
  have hlow : c*(|t|+2)/P≤‖b9 (1:DirichletCharacter ℂ 1) (σ+I*t)‖:=hl σ t hσ hσ2
  have hbound : ∀ w∈Metric.closedBall ((σ:ℂ)+I*t) (d/P^2),
      ‖deriv (b9 (1:DirichletCharacter ℂ 1)) w‖≤K*(|t|+2)*P:=by
    intro w hw
    obtain ⟨hre,hnorm⟩:=b3g hσ hσ2 hP hd.le hd1 hdε hw
    have h:=hb w hre
    calc
      _≤K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
      _ ≤ K₀*(3*X)*(3*X)^ε := by gcongr
      _ = K*(|t|+2)*P := by rw [Real.mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
  have hh := b2W n hP (by positivity : 0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
    (fun w _ => (b0m (1:DirichletCharacter ℂ 1)).analyticAt w) hbound hlow
  have he : ε*(2*n+2:ℕ)=1/2:=by
    dsimp [ε]
    push_cast
    field_simp
    ring
  have hpow : P^(2*n+2)=X^(1/2:ℝ):=by
    dsimp [P]
    rw [←Real.rpow_mul_natCast hX0.le,he]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] at hh
  change ‖iteratedDeriv n (bN (b9 (1:DirichletCharacter ℂ 1))) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
  rw [hpow] at hh
  apply hh.trans_eq
  dsimp [X]
  rw [Real.rpow_neg (by positivity : 0 ≤ |t|+2)]
  have ht : (|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
    rw [←Real.rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
    norm_num
  field_simp
  rw [←ht]
lemma b4b (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive→∀ σ t : ℝ,1≤σ→σ≤2 →
        ‖iteratedDeriv n (bN (b9 χ)) (σ+I*t)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
  obtain ⟨D₀,hD₀,h₀⟩:=b3l n
  obtain ⟨D₁,hD₁,h₁⟩:=b4a n
  refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
  intro q _ χ hχp σ t hσ hσ2
  have hq : 1 ≤ ((q:ℝ)+2)^(1/2:ℝ) := Real.one_le_rpow (by linarith [z6 (α:=ℝ) q]) (by norm_num)
  by_cases hχ : χ=1
  · subst χ
    have hq1 : q=1 := by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
    subst q
    have hq' : 1 ≤ ((1:ℝ)+2)^(1/2:ℝ) := by simpa only [Nat.cast_one] using hq
    have hb:=h₁ σ t hσ hσ2
    apply hb.trans
    have hc : D₁≤max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
      calc
        D₁≤max D₀ D₁:=le_max_right _ _
        _≤_:=le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
    simpa only [Nat.cast_one] using z1 hc (by positivity : 0 ≤ (|t|+2)^(-(3/2:ℝ)))
  · have hb:=h₀ q χ hχp hχ σ t hσ hσ2
    simp only [b9,hχ,ite_false]
    apply hb.trans
    exact z1 (z1 (le_max_left _ _) (by positivity)) (by positivity)
lemma b0B {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1≤s.re) : AnalyticAt ℂ (bN (b9 χ)) s:=by
  have h₀ : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have h₁ : s+1≠0:=by
    intro h
    have hh:=congrArg Complex.re h
    simp at hh
    linarith
  exact (b1u χ (b1c χ hs)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma b2v {f : ℂ→ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z:=by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ];exact ih.deriv
lemma b5i {f : ℂ→ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ,AnalyticAt ℂ f (z+a*t)) :
    ContDiff ℝ ⊤ (fun t : ℝ => f (z+a*t)):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hr : ContDiffAt ℝ ⊤ (fun t : ℝ => (t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
  exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
    (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma b4w {f : ℂ→ℂ} {z a : ℂ}
    (hf : ∀ t : ℝ,AnalyticAt ℂ f (z+a*t)) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (z+a*t)) =
      fun t : ℝ => a^n*iteratedDeriv n f (z+a*t):=by
  induction n with
  | zero => ext t;simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have ha : HasDerivAt (fun t : ℝ => z+a*t) a t:=by
      convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
    have hd:=((b2v (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
    rw [iteratedDeriv_succ]
    simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
noncomputable def b0a (t : ℝ) : ℝ:=(1+|t|)^(-(3/2:ℝ))
lemma b1G : Integrable b0a:=by
  change Integrable (fun t : ℝ => (1+|t|)^(-(3/2:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma b1q {g : ℝ→ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t,‖g t‖≤M*b0a t) : Integrable g:=by
  exact (b1G.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma b2e {g : ℝ→ℂ} {M : ℝ} (hg : Continuous g)
    (hb : ∀ t,‖g t‖≤M*b0a t) :
    ∫ t,‖g t‖≤M*(∫ t,b0a t):=by
  rw [←integral_const_mul]
  exact integral_mono (b1q hg hb).norm
    (b1G.const_mul M) hb
lemma b5o {g : ℝ→ℂ} (hg : ContDiff ℝ ⊤ g)
    (hi : ∀ n : ℕ,Integrable (iteratedDeriv n g)) (n : ℕ) {M u : ℝ}
    (hb : (∫ t,‖iteratedDeriv n g t‖)≤M) (hu : 0<|u|) :
    ‖𝓕⁻ g u‖≤M/|u|^n:=by
  have he := congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
  have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n g) (-u)
  change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
  have hn':=hn.trans hb
  rw [he,norm_smul,norm_pow] at hn'
  have hc : ‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  simp only [Complex.ofReal_neg] at hn'
  rw [hc] at hn'
  rw [Real.fourierInv_eq_fourier_neg]
  apply (le_div_iff₀ (pow_pos hu n)).mpr
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hpow : |u|^n≤(2*Real.pi*|u|)^n:=by
    gcongr
    exact le_mul_of_one_le_left hu.le hπ
  nlinarith [z1 hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma b56 (σ : ℝ) (f : ℂ→ℂ) (a : ℂ) (x : ℝ) :
    mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:=by
  simp [mellinInv,smul_eq_mul,Complex.real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma b4Y {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ→ℂ) (n : ℕ) :
    mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
      if n=0 then 0 else a n*bv ((n:ℝ)*y):=by
  by_cases hn : n=0
  · simp [hn,mellinInv]
  rw [if_neg hn]
  have hi:=b4Q hσ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
  rw [←hi]
  simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,Complex.real_smul]
  rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (z6 n) hy.le]
  simp only [Complex.ofReal_natCast,Complex.cpow_neg]
  ring
lemma b0O {σ y : ℝ} (hy : 0<y) (a : ℕ→ℂ) (n : ℕ) (t : ℝ) :
    ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
      (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
  simp only [norm_mul,norm_div,norm_one,Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.neg_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
  ring
lemma b28 {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ→ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    (∀ n : ℕ,Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
    Summable (fun n : ℕ => ∫ t : ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
        (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
  have hc (n : ℕ) : Continuous (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
    have hz (t : ℝ) : (σ:ℂ)+t*I≠0:=by
      intro hh;have:=congrArg Complex.re hh;simp at this;linarith
    have hz1 (t : ℝ) : (σ:ℂ)+t*I+1≠0:=by
      intro hh;have:=congrArg Complex.re hh;simp at this;linarith
    have hd : Continuous (fun t : ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)) := by fun_prop
    have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
    apply (he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
    apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
    by_cases hn : n=0
    · simpa [hn] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
    · simp only [LSeries.term_of_ne_zero hn]
      apply continuous_const.div
      · exact (show Continuous (fun t : ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
          (.inl (Nat.cast_ne_zero.mpr hn))
      · intro t;exact Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn))
  have hnorm (n : ℕ) : Integrable (fun t : ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
      (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
    simp_rw [b0O hy]
    exact (b02 hσ).norm.const_mul _
  refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
  simp_rw [b0O hy,integral_const_mul]
  exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma b4k {σ y : ℝ} (hσ : 1≤σ) (hy : 0<y)
    (a : ℕ→ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
      ∑' n : ℕ,if n=0 then 0 else a n*bv ((n:ℝ)*y):=by
  obtain ⟨hi,hs⟩:=b28 hσ hy a ha
  have he:=integral_tsum_of_summable_integral_norm hi hs
  simp only [mellinInv,smul_eq_mul,Complex.real_smul]
  simp only [LSeries,←tsum_div_const,←tsum_mul_left]
  rw [←he,←tsum_mul_left]
  apply tsum_congr
  intro n
  exact b4Y hσ hy a n
noncomputable def b29 (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma b57 {x : ℝ} (hx : 0<x) (a : ℕ→ℂ) :
    (∑' n : ℕ,if n=0 then 0 else a n*bv ((n:ℝ)*(1/x)))=b29 a x:=by
  classical
  rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊)]
  · apply z4 rfl
    intro n hn
    obtain ⟨hn0,hnx⟩:=zb.mp hn
    have hn0' : (0:ℝ)<n := by exact_mod_cast hn0
    have hnx' : (n:ℝ)≤x:=(Nat.le_floor_iff hx.le).mp hnx
    have hm0 : 0<(n:ℝ)*(1/x):=mul_pos hn0' (one_div_pos.mpr hx)
    have hm1 : (n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
    rw [if_neg (by omega : n≠0),bv,
      Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
    push_cast
    ring
  · intro n hn
    by_cases hn0 : n=0
    · simp [hn0]
    have hnx : x<(n:ℝ):=by
      have hnot : ¬n≤⌊x⌋₊ := by intro h; exact hn (zb.mpr ⟨Nat.pos_of_ne_zero hn0,h⟩)
      exact lt_of_not_ge (fun h => hnot ((Nat.le_floor_iff hx.le).mpr h))
    have hm1 : ¬(n:ℝ)*(1/x)≤1 := by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
    rw [if_neg hn0,bv,
      Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma b5e {σ x : ℝ} (hσ : 1≤σ) (hx : 0<x)
    (a : ℕ→ℂ) (ha : LSeriesSummable a (σ:ℂ)) :
    mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=b29 a x:=by
  rw [b4k hσ (one_div_pos.mpr hx) a ha,b57 hx]
open Complex Real Set MeasureTheory Filter Topology
noncomputable def bW (y : ℝ) : ℂ :=
  (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*bv y-bv y)
lemma b1r {s : ℂ} (hs : 1<s.re) :
    HasMellin bW s (1/((s-1)*s*(s+1))):=by
  have h₀ := b0s (s:=s) (by linarith)
  have h₁ := b0s (s:=s+(-1)) (by simp; linarith)
  have hshift : MellinConvergent (fun t : ℝ => (t:ℂ)^(-1:ℂ) • bv t) s :=
    MellinConvergent.cpow_smul.mpr h₁.1
  have hm:=mellin_cpow_smul bv s (-1)
  have hh:=hasMellin_sub hshift h₀.1
  rw [hm,h₁.2,h₀.2] at hh
  have hhalf:=hasMellin_const_smul hh.1 (1/2:ℂ)
  rw [hh.2] at hhalf
  have he : (1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
      1/((s-1)*s*(s+1)):=by
    have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
    have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [show s+-1+1=s by ring,←sub_eq_add_neg]
    simp only [smul_eq_mul]
    field_simp [hs0,hs1,hs2]
    ring
  rw [he] at hhalf
  change HasMellin (fun t : ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*bv t-bv t)) s _
  simpa only [smul_eq_mul] using hhalf
lemma b3d {y : ℝ} (hy : 0<y) :
    ContinuousAt bW y:=by
  apply continuousAt_const.mul
  apply ContinuousAt.sub _ (b0z hy)
  apply ContinuousAt.mul _ (b0z hy)
  simp only [Complex.cpow_neg_one]
  have hr : ContinuousAt (fun t : ℝ => (t:ℂ)) y:=Complex.continuous_ofReal.continuousAt
  exact hr.inv₀ (Complex.ofReal_ne_zero.mpr hy.ne')
lemma b0P {σ : ℝ} (hσ : 1<σ) :
    VerticalIntegrable (fun s : ℂ => 1/((s-1)*s*(s+1))) σ:=by
  have hn (t : ℝ) : ((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
    apply mul_ne_zero
    · apply mul_ne_zero
      · intro h;have:=congrArg Complex.re h;simp at this;linarith
      · intro h;have:=congrArg Complex.re h;simp at this;linarith
    · intro h;have:=congrArg Complex.re h;simp at this;linarith
  have hc : Continuous (fun t : ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
    continuous_const.div (by fun_prop) hn
  apply ((b02 hσ.le).norm.const_mul (1/(σ-1))).mono'
    hc.aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_div,norm_one,norm_mul,norm_mul]
  have hl : σ-1 ≤ ‖(σ:ℂ)+t*I-1‖ := by simpa using Complex.re_le_norm ((σ:ℂ)+t*I-1)
  have hn0 : 0<‖(σ:ℂ)+t*I-1‖ := lt_of_lt_of_le (by linarith) hl
  have hh : 1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1) := one_div_le_one_div_of_le (by linarith) hl
  simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
    using z1 hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma b58 {σ y : ℝ} (hσ : 1<σ) (hy : 0<y) :
    mellinInv σ (fun s : ℂ => 1/((s-1)*s*(s+1))) y=bW y:=by
  have hm (t : ℝ) : mellin bW (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
    (b1r (by simpa using hσ)).2
  have hf : VerticalIntegrable (mellin bW) σ:=by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact b0P hσ
  rw [←mellinInv_mellin_eq σ bW hy
    (b1r (by simpa using hσ)).1 hf (b3d hy)]
  simp only [mellinInv,hm]
lemma b59 {x : ℝ} (hx : 1≤x) :
    bW (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
  have hx0 : 0<x := by linarith
  have hy : 0<1/x:=one_div_pos.mpr hx0
  have hy1 : 1/x≤1:=(div_le_one hx0).mpr hx
  rw [bW,b3E hy,max_eq_left (by linarith : 0≤1-1/x)]
  simp only [Complex.cpow_neg_one,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hx0.ne'
  field_simp
  ring
lemma b2X {σ y : ℝ} (hy : 0<y) {f : ℂ→ℂ}
    (hf : VerticalIntegrable f σ) :
    Integrable (fun t : ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
  have he : Continuous (fun t : ℝ => -((σ:ℂ)+t*I)) := by fun_prop
  have hc:=he.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
  apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with t
  change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤y^(-σ)*‖f ((σ:ℂ)+t*I)‖
  simp only [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,Complex.neg_re,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma b1H {σ y : ℝ} (hy : 0<y) {f g : ℂ→ℂ}
    (hf : VerticalIntegrable f σ) (hg : VerticalIntegrable g σ) :
    mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
  simp only [mellinInv,smul_eq_mul,Complex.real_smul,mul_add]
  rw [integral_add (b2X hy hf) (b2X hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable def bL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) : ℂ:=bN (b9 χ) (σ+2*π*t*I)
lemma b1s {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) : ContDiff ℝ ⊤ (bL χ σ):=by
  have h : ∀ t : ℝ,AnalyticAt ℂ (bN (b9 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
    intro t
    apply b0B
    simpa using hσ
  convert b5i h using 1
  ext t
  dsimp [bL]
  congr 1
  ring
lemma b2w {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1≤σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (bL χ σ) t=
      ((2:ℂ)*π*I)^n*iteratedDeriv n (bN (b9 χ)) (σ+2*π*t*I):=by
  have h : ∀ t : ℝ,AnalyticAt ℂ (bN (b9 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
    intro t
    apply b0B
    simpa using hσ
  have he : bL χ σ=(fun t : ℝ => bN (b9 χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
    ext t
    dsimp [bL]
    congr 1
    ring
  simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (b4w h n) t
lemma b2a (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ σ t : ℝ,1≤σ→σ≤2 →
        ‖iteratedDeriv n (bL χ σ) t‖ ≤
          (D*((q:ℝ)+2)^(1/2:ℝ))*b0a t:=by
  obtain ⟨D,hD,hb⟩:=b4b n
  refine ⟨(2*π)^n*D,by positivity,?_⟩
  intro q _ χ hp σ t hσ hσ2
  have he : (σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ) := by push_cast; ring
  rw [b2w χ hσ,norm_mul,norm_pow,he]
  have hc : ‖(2:ℂ)*π*I‖=2*π := by simp [abs_of_pos pi_pos]
  rw [hc]
  have ht : (|2*π*t|+2)^(-(3/2:ℝ))≤b0a t:=by
    dsimp [b0a]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
      norm_num
      nlinarith [abs_nonneg t,pi_gt_three]
    · norm_num
  calc
    _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
      z0 (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
    _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*b0a t) := by gcongr
    _ = _ := by ring
lemma b12 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) (n : ℕ) :
    Integrable (iteratedDeriv n (bL χ σ)):=by
  obtain ⟨D,hD,hb⟩:=b2a n
  exact b1q
    ((b1s χ hσ).continuous_iteratedDeriv n (by simp))
    (hb q χ hp σ · hσ hσ2)
lemma b4c (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ σ x : ℝ,1≤σ→σ≤2→1<x →
        ‖mellinInv σ (bN (b9 χ)) (1/x)‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n:=by
  obtain ⟨D,hD,hb⟩:=b2a n
  let J : ℝ := ∫ t,b0a t
  refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x:=Real.log_pos hx
  have hi:=b12 χ hp hσ hσ2
  have hg:=b1s χ hσ
  have hb' : (∫ t,‖iteratedDeriv n (bL χ σ) t‖)≤D*((q:ℝ)+2)^(1/2:ℝ)*J :=
    b2e (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
  have hf := b5o hg hi n hb' (u:=Real.log x) (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1/x))=Real.log x := by simp
  rw [he]
  change (1/x)^(-σ)*‖𝓕⁻ (bL χ σ) (Real.log x)‖≤_
  rw [one_div,Real.inv_rpow hx0.le,←Real.rpow_neg hx0.le,neg_neg]
  have hJ : J ≤ |J|+1 := by linarith [le_abs_self J]
  have hfac : 0≤ D*((q:ℝ)+2)^(1/2:ℝ) := by positivity
  calc
    _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Real.log x|^n) := z0 hf (by positivity)
    _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Real.log x)^n):=by
      rw [abs_of_pos hlog]
      gcongr
    _ = _ := by ring
open Complex Real Set MeasureTheory Filter Topology
noncomputable def bk {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n:ZMod q)*(ArithmeticFunction.vonMangoldt n:ℂ)
noncomputable def bn {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ:=by
  classical
  exact if χ=1 then 1 else 0
lemma b2j {q : ℕ} (χ : DirichletCharacter ℂ q) : ‖bn χ‖≤1:=by
  unfold bn
  split_ifs <;> norm_num
lemma b3F {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeriesSummable (bk χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma b3U {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖bk χ n‖≤Real.log n:=by
  rw [bk,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg z7]
  exact (mul_le_of_le_one_left z7 (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log
lemma b5a {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1<s.re) :
    LSeries (bk χ) s/(s*(s+1))=
      bN (b9 χ) s+bn χ*(1/((s-1)*s*(s+1))):=by
  have he:=b38 χ hs
  change bO χ s=LSeries (bk χ) s-_ at he
  have hlog : bN (b9 χ) s=bO χ s/(s*(s+1)):=rfl
  have hs0 : s≠0 := by intro h; simp [h] at hs; norm_num at hs
  have hs1 : s-1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs2 : s+1≠0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [hlog,he,bn]
  split_ifs <;> field_simp <;> ring
lemma b3m {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ : ℝ} (hσ : 1≤σ) (hσ2 : σ≤2) :
    VerticalIntegrable (bN (b9 χ)) σ:=by
  have hπ : (2*π:ℝ)≠0 := by positivity
  have hi:=(b12 χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
  simp only [iteratedDeriv_zero] at hi
  have he : (fun t : ℝ => bL χ σ ((2*π)⁻¹*t))=
      (fun t : ℝ => bN (b9 χ) (σ+t*I)):=by
    ext t
    dsimp [bL]
    congr 1
    push_cast
    field_simp
  rwa [he] at hi
lemma b4Z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {σ x : ℝ} (hσ : 1<σ) (hσ2 : σ≤2) (hx : 0<x) :
    mellinInv σ (bN (b9 χ)) (1/x)=
      b29 (bk χ) x-bn χ*bW (1/x):=by
  have he : b29 (bk χ) x=
      mellinInv σ (bN (b9 χ)) (1/x)+bn χ*bW (1/x):=by
    rw [←b5e hσ.le hx _ (b3F χ (by simpa using hσ))]
    calc
      _=mellinInv σ (fun s => bN (b9 χ) s+
          bn χ*(1/((s-1)*s*(s+1)))) (1/x):=by
        unfold mellinInv
        congr 1
        apply integral_congr_ae
        filter_upwards [] with t
        rw [b5a χ (by simpa using hσ)]
      _=mellinInv σ (bN (b9 χ)) (1/x)+
          mellinInv σ (fun s => bn χ*(1/((s-1)*s*(s+1)))) (1/x) :=
        b1H (one_div_pos.mpr hx)
          (b3m χ hp hσ.le hσ2) ((b0P hσ).const_mul _)
      _ = _ := by rw [b56,b58 hσ (one_div_pos.mpr hx)]
  linear_combination -he
lemma b4x (n : ℕ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ σ x : ℝ,1<σ→σ≤2→1<x →
        ‖b29 (bk χ) x-bn χ*(x:ℂ)/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Real.log x)^n+1:=by
  obtain ⟨D,hD,hb⟩:=b4c n
  refine ⟨D,hD,?_⟩
  intro q _ χ hp σ x hσ hσ2 hx
  have he := b4Z χ hp hσ hσ2 (by linarith : 0<x)
  rw [b59 hx.le] at he
  have he' : b29 (bk χ) x-bn χ*(x:ℂ)/2=
      mellinInv σ (bN (b9 χ)) (1/x)+bn χ*((-1+1/(2*x):ℝ):ℂ):=by
    push_cast at he ⊢
    linear_combination -he
  rw [he']
  apply (norm_add_le _ _).trans
  apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht : |-1+1/(2*x)|≤1:=by
    rw [abs_le]
    have hx0 : 0<x := by linarith
    have ht0 : 0≤1/(2*x) := by positivity
    have ht1 : 1/(2*x)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    constructor <;> linarith
  exact (mul_le_mul (b2j χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
noncomputable def bM (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  ∑ n∈Finset.Ioc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma b3V {x h : ℝ} (hh : 0≤h) (a : ℕ→ℂ) :
    bM a (x+h)-bM a x=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)+
      ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
  classical
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have he : Finset.Ioc 0 ⌊x+h⌋₊=Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext n
    simp only [zb,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊):=by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [zb] at h₁ h₂
    omega
  unfold bM
  rw [he,Finset.sum_union hd]
  have hs : (∑ n∈Finset.Ioc 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
      (h:ℂ)*(∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)+
      ∑ n∈Finset.Ioc 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply z4 rfl
    intro n _
    push_cast
    ring
  rw [hs]
  ring
lemma b3W {x h L : ℝ} (hx : 0≤x) (hh : 0≤h) (hL : 0≤L)
    (a : ℕ→ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
    ‖∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
  have hfloor : ⌊x⌋₊≤⌊x+h⌋₊ := Nat.floor_mono (by linarith)
  have hn (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      0≤x+h-(n:ℝ)∧x+h-(n:ℝ)≤h:=by
    obtain ⟨h₁,h₂⟩:=zb.mp hn
    have hlo : x<(n:ℝ):=by
      have hn' : (⌊x⌋₊:ℝ)+1≤n := by exact_mod_cast h₁
      linarith [Nat.lt_floor_add_one x]
    have hup : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp h₂
    constructor <;> linarith
  have hc : ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤h+1:=by
    rw [Nat.card_Ioc,Nat.cast_sub hfloor]
    have hlo:=Nat.lt_floor_add_one x
    have hup := Nat.floor_le (by linarith : 0≤x+h)
    linarith
  calc
    _≤∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=norm_sum_le _ _
    _≤∑ _n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
      apply z5
      intro n hn'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn n hn').1]
      exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
    _ = ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L) := by simp
    _≤_:=z1 hc (mul_nonneg hh hL)
lemma b5f {x h L : ℝ} (hx : 0≤x) (hh : 0<h) (hL : 0≤L)
    (a : ℕ→ℂ) (δ : ℂ) (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
    ‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
      (‖bM a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
        ‖bM a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
  let T:=∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
  let E (y : ℝ):=bM a y-δ*(y:ℂ)^2/2
  have he : (h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
      (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
    have hd:=b3V (x:=x) hh.le a
    change bM a (x+h)-bM a x=_+T at hd
    dsimp [E]
    push_cast
    linear_combination -hd
  have hn : h*‖(∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
    calc
      _=‖(h:ℂ)*((∑ n∈Finset.Ioc 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
      _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
      _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
        have hT : ‖T‖≤(h+1)*(h*L):=b3W hx hh.le hL a ha
        have hδ : ‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by
          simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
        rw [hδ]
        exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
  have hd : h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
      (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2 := by field_simp
  dsimp [E] at hn hd
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [mul_comm _ h,mul_comm _ h,hd]
  exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma b2x (a : ℕ→ℂ) {x : ℝ} (hx : 0<x) :
    bM a x=(x:ℂ)*b29 a x:=by
  unfold bM b29
  rw [Finset.mul_sum]
  apply z4 rfl
  intro n hn
  have hx0 : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  push_cast
  field_simp
lemma b50 {x : ℝ} (hx : 1<x) :
    x^(1+1/Real.log x)=Real.exp 1*x:=by
  have hx0 : 0<x := by linarith
  have hlog : Real.log x≠0:=(Real.log_pos hx).ne'
  rw [Real.rpow_add hx0,Real.rpow_one,Real.rpow_def_of_pos hx0]
  rw [mul_one_div_cancel hlog]
  ring
lemma b3X (a : ℝ) :
    ∃ D : ℝ,0<D∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ x : ℝ,1<x→1≤Real.log x →
        ‖bM (bk χ) x-bn χ*(x:ℂ)^2/2‖ ≤
          D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-a)+x:=by
  obtain ⟨D,hD,hb⟩:=b4x ⌈a⌉₊
  refine ⟨D*Real.exp 1,by positivity,?_⟩
  intro q _ χ hp x hx hL
  have hx0 : 0<x := by linarith
  have hlog : 0<Real.log x:=Real.log_pos hx
  have hσ : 1<1+1/Real.log x := by linarith [one_div_pos.mpr hlog]
  have hσ2 : 1+1/Real.log x≤2:=by
    have : 1/Real.log x≤1:=(div_le_one hlog).mpr hL
    linarith
  have he : bM (bk χ) x-bn χ*(x:ℂ)^2/2=
      (x:ℂ)*(b29 (bk χ) x-bn χ*(x:ℂ)/2):=by
    rw [b2x _ hx0]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
  calc
    _≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Real.log x)/(Real.log x)^⌈a⌉₊+1) :=
      z0 (hb q χ hp _ x hσ hσ2 hx) hx0.le
    _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Real.log x)^(-(⌈a⌉₊:ℝ))+x:=by
      rw [b50 hx,Real.rpow_neg hlog.le,Real.rpow_natCast]
      ring
    _≤_:=by
      have hn : a≤(⌈a⌉₊:ℝ):=Nat.le_ceil a
      gcongr
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma b2Y (A B : ℝ) (hA : 0<A) (hB : 0<B) :
    ∃ M : ℝ,0<M∧∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),χ.IsPrimitive →
      ∀ x : ℝ,2≤x→1≤Real.log x→(Real.log x)^(2*A+2)≤x →
        (q:ℝ)≤(Real.log x)^B →
        ‖b5 x χ‖≤M*x*(Real.log x)^(-A):=by
  obtain ⟨D,hD,hb⟩:=b3X (B+2*A+2)
  refine ⟨15*D+8,by positivity,?_⟩
  intro q _ χ hp x hx hL hpower hq
  let L:=Real.log x
  let K:=A+2
  let a:=B+2*A+2
  let Q:=((q:ℝ)+2)^(1/2:ℝ)
  let h:=x/L^K
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hL0 : 0<L:=lt_of_lt_of_le zero_lt_one hL
  have hK : 0<K := by dsimp [K]; linarith
  have ha : 0<a := by dsimp [a]; linarith
  have hpK : 0<L^K:=Real.rpow_pos_of_pos hL0 _
  have hh0 : 0<h:=div_pos hx0 hpK
  have hK1 : 1≤L^K:=Real.one_le_rpow hL hK.le
  have hhx : h≤x:=(div_le_self hx0.le hK1)
  have hKh : L^K≤x:=by
    apply (z3 hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
    exact hpower
  have hh1 : 1≤h := (le_div_iff₀ hpK).mpr (by simpa using hKh)
  have hyx : x≤x+h := by linarith
  have hy : 1<x+h := by linarith
  have hy2 : x+h≤2*x := by linarith
  have hLy : L≤Real.log (x+h):=Real.log_le_log hx0 hyx
  have hLy1 : 1≤Real.log (x+h):=hL.trans hLy
  have hLy2 : Real.log (x+h)≤2*L:=by
    calc
      _ ≤ Real.log (x^2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; rfl
  have hQ0 : 0≤Q := by dsimp [Q]; positivity
  have hQ : Q≤3*L^B:=by
    have hq2 : 1≤(q:ℝ)+2 := by have := z6 (α:=ℝ) q; linarith
    have hqpow : Q≤(q:ℝ)+2:=by
      simpa only [Real.rpow_one] using
        z3 hq2 (show (1/2:ℝ)≤1 by norm_num)
    have hLB : 1≤L^B:=Real.one_le_rpow hL hB.le
    linarith
  let E (y : ℝ):=‖bM (bk χ) y-bn χ*(y:ℂ)^2/2‖
  have hEx : E x≤D*Q*x^2*L^(-a)+x:=hb q χ hp x hx1 hL
  have hEy : E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
    calc
      _≤D*Q*(x+h)^2*(Real.log (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy hLy1
      _≤D*Q*(2*x)^2*L^(-a)+2*x:=by
        apply add_le_add _ hy2
        apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
        gcongr
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
      ‖bk χ n‖≤2*L:=by
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := (zb.mp hn).1; omega)
    have hnx : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith : 0≤x+h)).mp (zb.mp hn).2
    exact (b3U χ n).trans ((Real.log_le_log hn0 hnx).trans hLy2)
  have heq : b5 x χ=
      (∑ n∈Finset.Ioc 0 ⌊x⌋₊,bk χ n)-bn χ*(x:ℂ):=by
    classical
    simp only [b5,bt,bk,bn]
    split_ifs <;> simp
  rw [heq]
  have hu := b5f hx0.le hh0 (show 0≤2*L by positivity)
    (bk χ) (bn χ) hcoeff
  change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖bn χ‖*h/2 at hu
  have hδ : ‖bn χ‖*h/2≤h:=by
    have:=z1 (b2j χ) hh0.le
    linarith
  have htail : (h+1)*(2*L)≤4*h*L := by nlinarith
  have herr : (E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
    calc
      _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
        apply zd _ hh0.le
        linarith
      _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h := by gcongr
      _ = (15*D*L^B*x^2*L^(-a)+3*x)/h := by ring
      _=15*D*x*L^(-A)+3*L^K:=by
        dsimp [h]
        rw [div_eq_mul_inv,inv_div]
        have hr : L^B*L^(-a)*L^K=L^(-A):=by
          rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
          congr 1
          dsimp [a,K]
          ring
        field_simp
        linear_combination 15*D*x*hr
      _≤_:=by
        have ht : L^K≤x*L^(-A):=by
          calc
            _ = L^(2*A+2)*L^(-A) := by rw [←Real.rpow_add hL0]; congr 1; dsimp [K]; ring
            _ ≤ _ := z1 hpower (by positivity)
        nlinarith [ht]
  have hsmall : h≤x*L^(-A):=by
    dsimp [h]
    rw [div_eq_mul_inv,←Real.rpow_neg hL0.le]
    exact z0
      (z3 hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
  have htail' : 4*h*L≤4*x*L^(-A):=by
    calc
      _=4*x*L^(1-K):=by
        dsimp [h]
        rw [div_eq_mul_inv,Real.rpow_sub hL0,Real.rpow_one]
        ring
      _≤_:=z0
        (z3 hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
  calc
    _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖bn χ‖*h/2:=hu
    _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
      add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
    _ = _ := by ring
lemma b5x : b5c:=by
  intro A B hA hB
  obtain ⟨M,hM,hb⟩:=b2Y A B hA hB
  have hevent : ∀ᶠ x : ℝ in atTop,2≤x∧1≤Real.log x∧(Real.log x)^(2*A+2)≤x:=by
    filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
      b10 (2*A+2) (by norm_num : (0:ℝ)<1)] with x hx hex hp
    refine ⟨hx,?_,by simpa only [Real.rpow_one] using hp⟩
    rw [←Real.log_exp (1:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hex
  obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp hevent
  refine ⟨M,hM,max x₀ 2,by have := le_max_right x₀ (2:ℝ); linarith,?_⟩
  intro x hx d hd hdlog χ hχ
  let : NeZero d:=⟨ne_of_gt hd⟩
  obtain ⟨hx2,hlog,hpower⟩:=hx₀ x ((le_max_left _ _).trans hx)
  exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov : BombieriVinogradov :=
  b1E b5x
end LargePrimeGaps
end OAI
namespace MaynardH2
open scoped BigOperators
lemma m24 (n : ℕ) :
    1+(n : ℝ) / 2≤∑ j∈Finset.range (2 ^ n),(1 : ℝ) / ((j+1 : ℕ) : ℝ):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    rw [hpow,Finset.sum_range_add]
    have htail : (1 : ℝ) / 2≤∑ j∈Finset.range (2 ^ n),(1 : ℝ) / ((2 ^ n+j+1 : ℕ) : ℝ):=by
      have hterm : ∀ j∈Finset.range (2 ^ n),
          (1 : ℝ) / (2*(2 ^ n : ℝ))≤(1 : ℝ) / ((2 ^ n+j+1 : ℕ) : ℝ):=by
        intro j hj
        have hjlt : j<2 ^ n:=zc.mp hj
        have hpos : (0 : ℝ) < ((2 ^ n + j + 1 : ℕ) : ℝ) := by positivity
        rw [one_div_le_one_div (by positivity) hpos]
        have hle : 2 ^ n + j + 1 ≤ 2 * 2 ^ n := by omega
        exact_mod_cast hle
      calc (1 : ℝ) / 2
          = (2 ^ n : ℝ)*((1 : ℝ) / (2*(2 ^ n : ℝ))):=by
              have hne : (2 ^ n : ℝ) ≠ 0 := by positivity
              field_simp
        _=∑ _j∈Finset.range (2 ^ n),(1 : ℝ) / (2*(2 ^ n : ℝ)):=by
              simp [Finset.sum_const,nsmul_eq_mul]
        _≤∑ j∈Finset.range (2 ^ n),(1 : ℝ) / ((2 ^ n+j+1 : ℕ) : ℝ) :=
              z5 hterm
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
lemma m2g (B : ℕ) (hB : 1≤B) :
    1≤∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2 ∧
    ∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2≤2 - 1 / (B : ℝ):=by
  induction B with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      obtain ⟨hlo,hhi⟩:=ih hm
      rw [Finset.sum_range_succ]
      constructor
      · have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith
      · have hstep : (1 : ℝ) / ((m+1+1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((m+1 : ℕ) : ℝ) - 1 / ((m+1+1 : ℕ) : ℝ):=by
          have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
          have hdiff : 1 / ((m+1 : ℕ) : ℝ) - 1 / ((m+1+1 : ℕ) : ℝ) =
              1 / (((m+1 : ℕ) : ℝ)*((m+1+1 : ℕ) : ℝ)):=by
            field_simp
            push_cast
            ring
          rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
          have hle : ((m+1 : ℕ) : ℝ)≤((m+1+1 : ℕ) : ℝ):=by
            exact_mod_cast Nat.le_succ (m+1)
          nlinarith
        linarith
lemma m0f {k L : ℕ} (hL : 1≤L) (m : Fin k)
    (w : Fin k→Fin L→ℝ) :
    ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL⟩),
      ∏ i∈Finset.univ.erase m,w i (a i) =
    ∏ i∈Finset.univ.erase m,∑ b : Fin L,w i b:=by
  let S : Finset (Fin k):=Finset.univ.erase m
  have hprod : ∏ i∈S,∑ b : Fin L,w i b =
      ∑ f∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun f => f m=⟨0,hL⟩),
        ∏ i∈S,w i (f i):=by
    rw [Finset.prod_sum]
    symm
    refine Finset.sum_nbij'
      (fun f => fun i _ => f i)
      (fun g => fun i => if hi : i∈S then g i hi else ⟨0,hL⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro f _
      exact Finset.mem_pi.mpr (fun i _ => Finset.mem_univ (f i))
    · intro g _
      rw [z8]
      exact ⟨Finset.mem_univ _, by simp [S]⟩
    · intro f hf
      rw [z8] at hf
      funext i
      by_cases hi : i∈S
      · simp [hi]
      · have him : i=m:=by
          by_contra hne
          exact hi (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩)
        subst him
        simp [hi,hf.2]
    · intro g _
      funext i hi
      simp [hi]
    · intro f _
      exact (Finset.prod_attach S (fun i => w i (f i))).symm
  exact hprod.symm
lemma m13 (M_target : ℝ) (B k L : ℕ)
    (hB4 : 4≤B) (hkB : k=4*B)
    (hS1_gt : 8*max M_target 0+16<∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ))
    (hL_def : L=Nat.ceil (2*(k : ℝ) *
      ((∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ)) /
       (∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2)))+B) :
    ∃ (_ : 1≤k) (hL : 1≤L) (c : (Fin k→Fin L)→ℝ),
      (∀ a,0≤c a) ∧
      (∀ a,L<∑ i : Fin k,((a i).val+1)→c a=0) ∧
      0<∑ a : Fin k→Fin L,(c a) ^ 2 ∧
      M_target*(∑ a : Fin k→Fin L,(c a) ^ 2) <
        (1 / (L : ℝ))*∑ m : Fin k,
          ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL⟩),
            (∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
  have hB1 : 1 ≤ B := by omega
  set S0 : ℝ := ∑ j ∈ Finset.range B, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 with hS0_def
  set S1 : ℝ := ∑ j ∈ Finset.range B, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) with hS1_def
  have hS0_bounds:=m2g B hB1
  have hS0_ge : 1≤S0:=hS0_bounds.1
  have hS0_lt : S0<2:=by
    have hpos : (0 : ℝ) < 1 / (B : ℝ) := by positivity
    linarith [hS0_bounds.2]
  have hS1_gt16 : 16<S1:=by
    have : 0≤max M_target 0:=le_max_right _ _
    linarith
  set mu : ℝ := S1 / S0 with hmu_def
  have hmu_gt8 : 8<mu:=by
    rw [hmu_def, lt_div_iff₀ (by linarith)]
    linarith
  have hmu_ge1 : 1 ≤ mu := by linarith
  have hk1 : 1 ≤ k := by omega
  have hL_eq : L=Nat.ceil (2*(k : ℝ)*mu)+B:=hL_def
  have hL_ge_2kmu : 2*(k : ℝ)*mu≤((L - B : ℕ) : ℝ):=by
    have hsub : L - B = Nat.ceil (2 * (k : ℝ) * mu) := by omega
    rw [hsub]
    exact Nat.le_ceil _
  have hL_gt_k : k<L:=by
    have h1 : (k : ℝ)<2*(k : ℝ)*mu:=by
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      nlinarith
    have h2 : 2*(k : ℝ)*mu≤(L : ℝ):=by
      calc 2 * (k : ℝ) * mu ≤ (Nat.ceil (2 * (k : ℝ) * mu) : ℝ) := Nat.le_ceil _
        _≤(L : ℝ):=by
          have hle : Nat.ceil (2 * (k : ℝ) * mu) ≤ L := by omega
          exact_mod_cast hle
    exact_mod_cast lt_of_lt_of_le h1 h2
  have hL1 : 1 ≤ L := by omega
  have hBL : B ≤ L := by omega
  have hL_le : (L : ℝ)≤4*(k : ℝ)*mu:=by
    have hceil : (Nat.ceil (2*(k : ℝ)*mu) : ℝ)<2*(k : ℝ)*mu+1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hLcast : (L : ℝ)=(Nat.ceil (2*(k : ℝ)*mu) : ℝ)+(B : ℝ):=by
      rw [hL_eq];push_cast;ring
    have hkB_r : (k : ℝ) = 4 * (B : ℝ) := by rw [hkB]; push_cast; ring
    have hBpos : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4
    nlinarith
  let g : Fin L→ℝ:=fun a => if a.val<B then (1 : ℝ) / ((a.val+1 : ℕ) : ℝ) else 0
  have hg_nonneg : ∀ a,0≤g a:=by
    intro a;dsimp [g];split_ifs <;> positivity
  have hg_sum_sq : ∑ b : Fin L,(g b) ^ 2=S0:=by
    calc ∑ b : Fin L, (g b) ^ 2
        = ∑ j∈Finset.range L,if j<B then (1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2 else 0:=by
            rw [Fin.sum_univ_eq_sum_range (fun j => (if j<B then (1 : ℝ) / ((j+1 : ℕ) : ℝ) else 0) ^ 2) L]
            refine z4 rfl (fun j _ => ?_)
            split_ifs <;> ring
      _=∑ j∈(Finset.range L).filter (· < B),(1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2:=by
            rw [Finset.sum_filter]
      _=S0:=by
            rw [hS0_def];congr 1;ext j;simp only [z8,zc];omega
  have hg_sum : ∑ b : Fin L,g b=S1:=by
    calc ∑ b : Fin L, g b
        = ∑ j∈Finset.range L,if j<B then (1 : ℝ) / ((j+1 : ℕ) : ℝ) else 0 :=
            Fin.sum_univ_eq_sum_range (fun j => if j<B then (1 : ℝ) / ((j+1 : ℕ) : ℝ) else 0) L
      _=∑ j∈(Finset.range L).filter (· < B),(1 : ℝ) / ((j+1 : ℕ) : ℝ):=by
            rw [Finset.sum_filter]
      _=S1:=by
            rw [hS1_def];congr 1;ext j;simp only [z8,zc];omega
  have hg_mean : ∑ b : Fin L,((b.val+1 : ℕ) : ℝ)*(g b) ^ 2=S1:=by
    have h1 : ∀ b : Fin L,((b.val+1 : ℕ) : ℝ)*(g b) ^ 2=g b:=by
      intro b;dsimp [g];split_ifs
      · have hne : ((b.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      · ring
    simp_rw [h1]
    exact hg_sum
  have hS0_ne : S0 ≠ 0 := by linarith
  have hS1_eq_mu_S0 : S1=mu*S0:=by
    rw [hmu_def,div_mul_cancel₀ _ hS0_ne]
  have hg_centered : ∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu)*(g b) ^ 2=0:=by
    have h1 : ∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu)*(g b) ^ 2 =
        (∑ b : Fin L,((b.val+1 : ℕ) : ℝ)*(g b) ^ 2) -
        mu*(∑ b : Fin L,(g b) ^ 2):=by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine z4 rfl (fun b _ => by ring)
    rw [h1,hg_mean,hg_sum_sq,hS1_eq_mu_S0]
    ring
  have hg_var : ∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu) ^ 2*(g b) ^ 2≤(B : ℝ):=by
    have h1 : ∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu) ^ 2*(g b) ^ 2 =
        (∑ b : Fin L,((b.val+1 : ℕ) : ℝ) ^ 2*(g b) ^ 2) -
        2*mu*(∑ b : Fin L,((b.val+1 : ℕ) : ℝ)*(g b) ^ 2) +
        mu ^ 2*(∑ b : Fin L,(g b) ^ 2):=by
      simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine z4 rfl (fun b _ => by ring)
    have hsq : ∑ b : Fin L,((b.val+1 : ℕ) : ℝ) ^ 2*(g b) ^ 2=(B : ℝ):=by
      have hterm : ∀ b : Fin L,((b.val+1 : ℕ) : ℝ) ^ 2*(g b) ^ 2 =
          if b.val<B then (1 : ℝ) else 0:=by
        intro b;dsimp [g];split_ifs
        · have hne : ((b.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        · ring
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun j => if j<B then (1 : ℝ) else 0) L]
      rw [← Finset.sum_filter]
      have heq : (Finset.range L).filter (· < B)=Finset.range B:=by
        ext j;simp only [z8,zc];omega
      rw [heq]
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [h1,hsq,hg_mean,hg_sum_sq,hS1_eq_mu_S0]
    have hnn : 0 ≤ mu ^ 2 * S0 := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  let c : (Fin k→Fin L)→ℝ:=fun a =>
    if ∑ i : Fin k,((a i).val+1)≤L then ∏ i : Fin k,g (a i) else 0
  refine ⟨hk1,hL1,c,?_,?_,?_,?_⟩
  · intro a;dsimp [c];split_ifs
    · exact Finset.prod_nonneg (fun i _ => hg_nonneg (a i))
    · linarith
  · intro a hgt
    dsimp [c]
    rw [if_neg (not_le.mpr hgt)]
  · let a0 : Fin k→Fin L:=fun _ => ⟨0,hL1⟩
    have ha0 : c a0=1:=by
      dsimp [c,a0]
      have hsum : ∑ _i : Fin k, (0 + 1) = k := by simp
      rw [hsum, if_pos (by omega)]
      refine Finset.prod_eq_one (fun i _ => ?_)
      dsimp [g]; rw [if_pos (by omega)]; norm_num
    have hge : (c a0) ^ 2≤∑ a : Fin k→Fin L,(c a) ^ 2 :=
      Finset.single_le_sum (f:=fun a => (c a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a0)
    rw [ha0] at hge
    linarith
  · have hI_le : ∑ a : Fin k→Fin L,(c a) ^ 2≤S0 ^ k:=by
      calc ∑ a : Fin k → Fin L, (c a) ^ 2
          ≤ ∑ a : Fin k→Fin L,∏ i : Fin k,(g (a i)) ^ 2:=by
              refine z5 (fun a _ => ?_)
              dsimp [c];split_ifs
              · rw [Finset.prod_pow]
              · rw [zero_pow (by norm_num : 2 ≠ 0)]
                exact Finset.prod_nonneg (fun i _ => sq_nonneg _)
        _=∏ _i : Fin k,∑ b : Fin L,(g b) ^ 2:=by
              rw [Fintype.prod_sum]
        _=S0 ^ k:=by
              simp [hg_sum_sq]
    have hJm_ge : ∀ m : Fin k,
        (1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1) ≤
        ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL1⟩),
          (∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
      intro m
      let Um : Finset (Fin k→Fin L) :=
        (Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL1⟩)
      let Sm : Finset (Fin k):=Finset.univ.erase m
      have hSm_card : Sm.card = k - 1 := by simp [Sm]
      let W : (Fin k→Fin L)→ℝ:=fun a => ∏ i∈Sm,(g (a i)) ^ 2
      have hW_nonneg : ∀ a,0≤W a:=fun a => Finset.prod_nonneg (fun i _ => sq_nonneg _)
      have hW_sum : ∑ a∈Um,W a=S0 ^ (k - 1):=by
        calc ∑ a ∈ Um, W a
            = ∏ _i∈Sm,∑ b : Fin L,(g b) ^ 2:=m0f hL1 m (fun _ b => (g b) ^ 2)
          _ = S0 ^ (k - 1) := by simp [hg_sum_sq, hSm_card]
      let Y : (Fin k→Fin L)→ℕ:=fun a => ∑ i∈Sm,((a i).val+1)
      have hgood : ∀ a∈Um,Y a≤L - B →
          (∑ b : Fin L,c (Function.update a m b)) ^ 2=S1 ^ 2*W a:=by
        intro a _ hYa
        have hterm : ∀ b : Fin L,c (Function.update a m b) =
            g b*∏ i∈Sm,g (a i):=by
          intro b
          by_cases hb : b.val<B
          · have hsum_le : ∑ i : Fin k,((Function.update a m b i).val+1)≤L:=by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
              have heq : ∑ i∈Sm,((Function.update a m b i).val+1)=Y a:=by
                refine z4 rfl (fun i hi => ?_)
                have hne : i ≠ m:=(Finset.mem_erase.mp hi).1
                simp [Function.update_of_ne hne]
              simp only [Function.update_self]
              rw [heq]
              omega
            dsimp [c]
            rw [if_pos hsum_le,← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
            simp only [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl (fun i hi => ?_)
            have hne : i ≠ m:=(Finset.mem_erase.mp hi).1
            simp [Function.update_of_ne hne]
          · have hgb : g b = 0 := by dsimp [g]; rw [if_neg hb]
            rw [hgb,zero_mul]
            dsimp [c]
            split_ifs with hle
            · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
              simp [Function.update_self,hgb]
            · rfl
        simp_rw [hterm]
        rw [← Finset.sum_mul,hg_sum,mul_pow,← Finset.prod_pow]
      have hJm_good : S1 ^ 2*∑ a∈Um.filter (fun a => Y a≤L - B),W a ≤
          ∑ a∈Um,(∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
        rw [Finset.mul_sum]
        calc ∑ a ∈ Um.filter (fun a => Y a ≤ L - B), S1 ^ 2 * W a
            = ∑ a∈Um.filter (fun a => Y a≤L - B),
                (∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
              refine z4 rfl (fun a ha => ?_)
              rw [z8] at ha
              exact (hgood a ha.1 ha.2).symm
          _≤∑ a∈Um,(∑ b : Fin L,c (Function.update a m b)) ^ 2 :=
              z2 (Finset.filter_subset _ _)
                (fun _ _ _ => sq_nonneg _)
      have hvar_sum : ∑ a∈Um,((Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu) ^ 2*W a ≤
          (k : ℝ)*(B : ℝ)*S0 ^ (k - 1):=by
        have hY_rewrite : ∀ a,(Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu =
            ∑ i∈Sm,((((a i).val+1 : ℕ) : ℝ) - mu):=by
          intro a
          dsimp [Y]
          rw [Nat.cast_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hSm_card]
        simp_rw [hY_rewrite,sq,Finset.sum_mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ i∈Sm,
            ∑ a∈Um,∑ j∈Sm,
              ((((a i).val+1 : ℕ) : ℝ) - mu)*((((a j).val+1 : ℕ) : ℝ) - mu)*W a ≤
            (B : ℝ)*S0 ^ (k - 2):=by
          intro i hi
          rw [Finset.sum_comm]
          have hpair : ∀ j∈Sm,
              ∑ a∈Um,
                ((((a i).val+1 : ℕ) : ℝ) - mu)*((((a j).val+1 : ℕ) : ℝ) - mu)*W a =
              if j=i then
                (∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu) ^ 2*(g b) ^ 2)*S0 ^ (k - 2)
              else 0:=by
            intro j hj
            by_cases hji : j=i
            · subst j
              rw [if_pos rfl]
              let w : Fin k→Fin L→ℝ:=fun r b =>
                if r=i then (((b.val+1 : ℕ) : ℝ) - mu) ^ 2*(g b) ^ 2 else (g b) ^ 2
              have hrew : ∀ a,
                  ((((a i).val+1 : ℕ) : ℝ) - mu)*((((a i).val+1 : ℕ) : ℝ) - mu)*W a =
                  ∏ r∈Sm,w r (a r):=by
                intro a
                dsimp [W]
                rw [← Finset.mul_prod_erase Sm (fun r => (g (a r)) ^ 2) hi]
                rw [← Finset.mul_prod_erase Sm (fun r => w r (a r)) hi]
                have h1 : w i (a i)=((((a i).val+1 : ℕ) : ℝ) - mu) ^ 2*(g (a i)) ^ 2:=by
                  simp [w]
                have h2 : ∏ r∈Sm.erase i,w r (a r)=∏ r∈Sm.erase i,(g (a r)) ^ 2:=by
                  refine Finset.prod_congr rfl (fun r hr => ?_)
                  have hne : r ≠ i:=(Finset.mem_erase.mp hr).1
                  simp [w,hne]
                rw [h1,h2];ring
              simp_rw [hrew]
              rw [m0f hL1 m w]
              rw [← Finset.mul_prod_erase Sm _ hi]
              have h1 : ∑ b : Fin L,w i b =
                  ∑ b : Fin L,(((b.val+1 : ℕ) : ℝ) - mu) ^ 2*(g b) ^ 2:=by
                simp only [w,↓reduceIte]
              have h2 : ∏ r∈Sm.erase i,∑ b : Fin L,w r b=S0 ^ (k - 2):=by
                have heq : ∀ r∈Sm.erase i,∑ b : Fin L,w r b=S0:=by
                  intro r hr
                  have hne : r ≠ i:=(Finset.mem_erase.mp hr).1
                  simp only [w,hne,↓reduceIte,hg_sum_sq]
                rw [Finset.prod_congr rfl heq,Finset.prod_const]
                have hcard2 : (Sm.erase i).card=k - 2:=by
                  rw [Finset.card_erase_of_mem hi,hSm_card];omega
                rw [hcard2]
              rw [h1,h2]
            · rw [if_neg hji]
              let w : Fin k→Fin L→ℝ:=fun r b =>
                if r=i∨r=j then (((b.val+1 : ℕ) : ℝ) - mu)*(g b) ^ 2 else (g b) ^ 2
              have hrew : ∀ a,
                  ((((a i).val+1 : ℕ) : ℝ) - mu)*((((a j).val+1 : ℕ) : ℝ) - mu)*W a =
                  ∏ r∈Sm,w r (a r):=by
                intro a
                dsimp [W]
                rw [← Finset.mul_prod_erase Sm (fun r => (g (a r)) ^ 2) hi]
                rw [← Finset.mul_prod_erase Sm (fun r => w r (a r)) hi]
                have hj' : j∈Sm.erase i:=Finset.mem_erase.mpr ⟨hji,hj⟩
                rw [← Finset.mul_prod_erase (Sm.erase i) (fun r => (g (a r)) ^ 2) hj']
                rw [← Finset.mul_prod_erase (Sm.erase i) (fun r => w r (a r)) hj']
                have h1 : w i (a i)=((((a i).val+1 : ℕ) : ℝ) - mu)*(g (a i)) ^ 2:=by
                  simp [w]
                have h2 : w j (a j)=((((a j).val+1 : ℕ) : ℝ) - mu)*(g (a j)) ^ 2:=by
                  simp [w]
                have h3 : ∏ r∈(Sm.erase i).erase j,w r (a r) =
                    ∏ r∈(Sm.erase i).erase j,(g (a r)) ^ 2:=by
                  refine Finset.prod_congr rfl (fun r hr => ?_)
                  have hnej : r ≠ j:=(Finset.mem_erase.mp hr).1
                  have hnei : r ≠ i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                  simp [w,hnei,hnej]
                rw [h1,h2,h3];ring
              simp_rw [hrew]
              rw [m0f hL1 m w]
              refine Finset.prod_eq_zero hi ?_
              simp only [w,true_or,↓reduceIte]
              exact hg_centered
          rw [z4 rfl hpair]
          simp only [Finset.sum_ite_eq',hi,↓reduceIte]
          exact z1 hg_var (pow_nonneg (by linarith) _)
        calc ∑ i ∈ Sm, ∑ a ∈ Um, ∑ j ∈ Sm,
              ((((a i).val+1 : ℕ) : ℝ) - mu)*((((a j).val+1 : ℕ) : ℝ) - mu)*W a
            ≤ ∑ _i∈Sm,(B : ℝ)*S0 ^ (k - 2):=z5 hinner
          _=((k - 1 : ℕ) : ℝ)*((B : ℝ)*S0 ^ (k - 2)):=by
              rw [Finset.sum_const,hSm_card,nsmul_eq_mul]
          _≤(k : ℝ)*((B : ℝ)*S0 ^ (k - 1)):=by
              have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              have hpow_le : S0 ^ (k - 2)≤S0 ^ (k - 1) :=
                pow_le_pow_right₀ hS0_ge (by omega)
              have hBnn : (0 : ℝ)≤(B : ℝ):=z6 B
              have hpnn : 0 ≤ S0 ^ (k - 2) := pow_nonneg (by linarith) (k - 2)
              exact mul_le_mul hk_le (z0 hpow_le hBnn)
                (mul_nonneg hBnn hpnn) (z6 k)
          _ = (k : ℝ) * (B : ℝ) * S0 ^ (k - 1) := by ring
      have hbad : ∑ a∈Um.filter (fun a => ¬ Y a≤L - B),W a≤(1 / 2 : ℝ)*S0 ^ (k - 1):=by
        have hkpos : (0 : ℝ)<(k : ℝ):=Nat.cast_pos.mpr hk1
        have hBpos : (0 : ℝ)<(B : ℝ):=Nat.cast_pos.mpr hB1
        have hkmu_pos : 0 < (k : ℝ) * mu := mul_pos hkpos (by linarith)
        have hmarkov : ((k : ℝ)*mu) ^ 2*∑ a∈Um.filter (fun a => ¬ Y a≤L - B),W a ≤
            ∑ a∈Um,((Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu) ^ 2*W a:=by
          rw [Finset.mul_sum]
          calc ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L - B), ((k : ℝ) * mu) ^ 2 * W a
              ≤ ∑ a∈Um.filter (fun a => ¬ Y a≤L - B),
                  ((Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu) ^ 2*W a:=by
                refine z5 (fun a ha => ?_)
                rw [z8] at ha
                have hYgt : ((L - B : ℕ) : ℝ) < (Y a : ℝ) := by exact_mod_cast not_le.mp ha.2
                have hdiff : (k : ℝ)*mu≤(Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu:=by
                  have hksub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
                  have hmul : ((k - 1 : ℕ) : ℝ)*mu≤(k : ℝ)*mu :=
                    z1 hksub (by linarith)
                  linarith
                have hsq : ((k : ℝ)*mu) ^ 2≤((Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu) ^ 2:=by
                  rw [sq,sq]
                  exact mul_self_le_mul_self (le_of_lt hkmu_pos) hdiff
                exact z1 hsq (hW_nonneg a)
            _≤∑ a∈Um,((Y a : ℝ) - ((k - 1 : ℕ) : ℝ)*mu) ^ 2*W a :=
                z2 (Finset.filter_subset _ _)
                  (fun a _ _ => mul_nonneg (sq_nonneg _) (hW_nonneg a))
        have hcomb : ((k : ℝ)*mu) ^ 2*∑ a∈Um.filter (fun a => ¬ Y a≤L - B),W a ≤
            (k : ℝ)*(B : ℝ)*S0 ^ (k - 1):=hmarkov.trans hvar_sum
        have hkB_r : (k : ℝ) = 4 * (B : ℝ) := by rw [hkB]; push_cast; ring
        have hden : (0 : ℝ)<((k : ℝ)*mu) ^ 2:=sq_pos_of_pos hkmu_pos
        have hle1 : (k : ℝ)*(B : ℝ)≤(1 / 2 : ℝ)*((k : ℝ)*mu) ^ 2:=by
          have hmu2 : 1≤mu ^ 2:=by
            rw [sq];exact one_le_mul_of_one_le_of_one_le hmu_ge1 hmu_ge1
          have hk2 : (k : ℝ) * (B : ℝ) = (1 / 4 : ℝ) * (k : ℝ) ^ 2 := by rw [hkB_r]; ring
          have h1 : (1 / 4 : ℝ)*(k : ℝ) ^ 2≤(1 / 2 : ℝ)*(k : ℝ) ^ 2:=by
            have:=sq_nonneg (k : ℝ);linarith
          have h2 : (1 / 2 : ℝ)*(k : ℝ) ^ 2≤(1 / 2 : ℝ)*((k : ℝ)*mu) ^ 2:=by
            rw [mul_pow]
            have h3 : (k : ℝ) ^ 2*1≤(k : ℝ) ^ 2*mu ^ 2 :=
              z0 hmu2 (sq_nonneg _)
            linarith
          linarith
        have hcomb2 : ((k : ℝ)*mu) ^ 2*∑ a∈Um.filter (fun a => ¬ Y a≤L - B),W a ≤
            ((k : ℝ)*mu) ^ 2*((1 / 2 : ℝ)*S0 ^ (k - 1)):=by
          calc ((k : ℝ) * mu) ^ 2 * ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L - B), W a
              ≤ (k : ℝ)*(B : ℝ)*S0 ^ (k - 1):=hcomb
            _≤(1 / 2 : ℝ)*((k : ℝ)*mu) ^ 2*S0 ^ (k - 1) :=
                z1 hle1 (pow_nonneg (by linarith) _)
            _ = ((k : ℝ) * mu) ^ 2 * ((1 / 2 : ℝ) * S0 ^ (k - 1)) := by ring
        exact le_of_mul_le_mul_left hcomb2 hden
      have hsplit : ∑ a∈Um.filter (fun a => Y a≤L - B),W a +
          ∑ a∈Um.filter (fun a => ¬ Y a≤L - B),W a=S0 ^ (k - 1):=by
        rw [Finset.sum_filter_add_sum_filter_not,hW_sum]
      have hgood_ge : (1 / 2 : ℝ)*S0 ^ (k - 1) ≤
          ∑ a ∈ Um.filter (fun a => Y a ≤ L - B), W a := by linarith
      calc (1 / 2 : ℝ) * S1 ^ 2 * S0 ^ (k - 1)
          = S1 ^ 2 * ((1 / 2 : ℝ) * S0 ^ (k - 1)) := by ring
        _≤S1 ^ 2*∑ a∈Um.filter (fun a => Y a≤L - B),W a :=
            z0 hgood_ge (sq_nonneg S1)
        _≤∑ a∈Um,(∑ b : Fin L,c (Function.update a m b)) ^ 2:=hJm_good
    have hsum_Jm : (k : ℝ)*((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1)) ≤
        ∑ m : Fin k,
          ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL1⟩),
            (∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
      calc (k : ℝ) * ((1 / 2 : ℝ) * S1 ^ 2 * S0 ^ (k - 1))
          = ∑ _m : Fin k,((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1)):=by
              rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        _≤_:=z5 (fun m _ => hJm_ge m)
    have hS0_pow : S0 ^ k=S0*S0 ^ (k - 1):=by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    have hLHS : M_target*(∑ a : Fin k→Fin L,(c a) ^ 2)≤(max M_target 0)*S0 ^ k:=by
      have hInn : 0≤∑ a : Fin k→Fin L,(c a) ^ 2 :=
        zf (fun a _ => sq_nonneg _)
      calc M_target * (∑ a : Fin k → Fin L, (c a) ^ 2)
          ≤ (max M_target 0)*(∑ a : Fin k→Fin L,(c a) ^ 2) :=
            z1 (le_max_left _ _) hInn
        _≤(max M_target 0)*S0 ^ k :=
            z0 hI_le (le_max_right _ _)
    have hmid : (max M_target 0)*S0 ^ k <
        (1 / (L : ℝ))*((k : ℝ)*((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1))):=by
      have hLpos : (0 : ℝ)<(L : ℝ):=Nat.cast_pos.mpr hL1
      rw [one_div_mul_eq_div,lt_div_iff₀' hLpos]
      have hS0pos : 0 < S0 ^ (k - 1) := pow_pos (by linarith) (k - 1)
      have hkpos : (0 : ℝ)<(k : ℝ):=Nat.cast_pos.mpr hk1
      have hfac : 0<(k : ℝ)*mu*S0*S0 ^ (k - 1) :=
        mul_pos (mul_pos (mul_pos hkpos (by linarith)) (by linarith)) hS0pos
      have hkey : (L : ℝ)*((max M_target 0)*S0 ^ k) <
          (k : ℝ)*((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1)):=by
        calc (L : ℝ) * ((max M_target 0) * S0 ^ k)
            ≤ (4*(k : ℝ)*mu)*((max M_target 0)*S0 ^ k) :=
              z1 hL_le
                (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) k))
          _=((k : ℝ)*mu*S0*S0 ^ (k - 1))*(4*max M_target 0):=by
              rw [hS0_pow];ring
          _<((k : ℝ)*mu*S0*S0 ^ (k - 1))*((1 / 2 : ℝ)*S1) :=
              mul_lt_mul_of_pos_left (by linarith) hfac
          _=(k : ℝ)*((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1)):=by
              rw [hS1_eq_mu_S0];ring
      exact hkey
    have hRHS : (1 / (L : ℝ))*((k : ℝ)*((1 / 2 : ℝ)*S1 ^ 2*S0 ^ (k - 1))) ≤
        (1 / (L : ℝ))*∑ m : Fin k,
          ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL1⟩),
            (∑ b : Fin L,c (Function.update a m b)) ^ 2 :=
      z0 hsum_Jm (one_div_nonneg.mpr (z6 L))
    linarith
lemma exists_maynard_weights (M_target : ℝ) :
    ∃ (k L : ℕ) (_ : 1≤k) (hL : 1≤L) (c : (Fin k→Fin L)→ℝ),
      (∀ a,0≤c a) ∧
      (∀ a,L<∑ i : Fin k,((a i).val+1)→c a=0) ∧
      0<∑ a : Fin k→Fin L,(c a) ^ 2 ∧
      M_target*(∑ a : Fin k→Fin L,(c a) ^ 2) <
        (1 / (L : ℝ))*∑ m : Fin k,
          ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL⟩),
            (∑ b : Fin L,c (Function.update a m b)) ^ 2:=by
  let n : ℕ:=max 2 (Nat.ceil (16*max M_target 0+32))
  let B : ℕ:=2 ^ n
  have hn2 : 2≤n:=le_max_left _ _
  have hB4 : 4≤B:=by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
  have hS1_gt : 8*max M_target 0+16<∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ):=by
    have h1:=m24 n
    have h2 : 16*max M_target 0+32≤(n : ℝ):=by
      calc 16 * max M_target 0 + 32
          ≤ (Nat.ceil (16*max M_target 0+32) : ℝ):=Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast le_max_right 2 _
    linarith
  let k : ℕ:=4*B
  let L : ℕ:=Nat.ceil (2*(k : ℝ) *
    ((∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ)) /
     (∑ j∈Finset.range B,(1 : ℝ) / ((j+1 : ℕ) : ℝ) ^ 2)))+B
  obtain ⟨hk1,hL1,c,hc⟩:=m13 M_target B k L hB4 rfl hS1_gt rfl
  exact ⟨k,L,hk1,hL1,c,hc⟩
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
noncomputable def mq : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩
lemma m1V (a b : ℕ) :
    mq (a*b)=mq a*mq b:=by
  change ((↑(a*b) : ℝ))⁻¹=(a : ℝ)⁻¹*(b : ℝ)⁻¹
  rw [Nat.cast_mul,mul_inv]
lemma m2l : mq.IsMultiplicative :=
  ⟨by simp [mq], fun {_ _} _ => m1V _ _⟩
lemma m14 (f g : ArithmeticFunction ℝ) :
    (f*g).pmul mq=f.pmul mq*g.pmul mq:=by
  ext n
  simp only [pmul_apply,mul_apply,Finset.sum_mul]
  refine z4 rfl (fun x hx => ?_)
  rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1,m1V]
  ring
noncomputable def mb (W : ℕ) : ArithmeticFunction ℝ:=by
  classical
  exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient : ℝ))⁻¹ else 0, by simp⟩
lemma m0q (W : ℕ) : (mb W).IsMultiplicative:=by
  classical
  refine ⟨by simp [mb], ?_⟩
  intro a b hab
  change (if Squarefree (a*b)∧(a*b).Coprime W
      then (↑(a*b).totient : ℝ)⁻¹ else 0) =
    (if Squarefree a∧a.Coprime W then (↑a.totient : ℝ)⁻¹ else 0) *
    (if Squarefree b∧b.Coprime W then (↑b.totient : ℝ)⁻¹ else 0)
  have hc : (Squarefree (a*b)∧(a*b).Coprime W) ↔
      (Squarefree a∧a.Coprime W)∧(Squarefree b∧b.Coprime W):=by
    rw [Nat.squarefree_mul hab,Nat.coprime_mul_iff_left]
    tauto
  rw [Nat.totient_mul hab,Nat.cast_mul,mul_inv]
  by_cases ha : Squarefree a∧a.Coprime W
  · by_cases hb : Squarefree b∧b.Coprime W
    · rw [if_pos (hc.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb]
    · rw [if_neg (fun h => hb (hc.mp h).2),if_pos ha,if_neg hb,mul_zero]
  · rw [if_neg (fun h => ha (hc.mp h).1),if_neg ha,zero_mul]
noncomputable def mc (W : ℕ) : ArithmeticFunction ℝ :=
  ((μ : ArithmeticFunction ℝ).pmul mq)*mb W
lemma mS (W : ℕ) : (mc W).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul m2l).mul (m0q W)
lemma m0O (W : ℕ) :
    mc W*mq=mb W:=by
  have hzeta : (ζ : ArithmeticFunction ℝ).pmul mq=mq:=zeta_pmul _
  have hone : (1 : ArithmeticFunction ℝ).pmul mq=1:=by
    ext n
    rw [pmul_apply]
    by_cases hn : n=1 <;> simp [hn,one_apply,mq]
  have hinv : (μ : ArithmeticFunction ℝ).pmul mq*mq=1:=by
    calc
      _=(μ : ArithmeticFunction ℝ).pmul mq*(ζ : ArithmeticFunction ℝ).pmul mq:=by
        rw [hzeta]
      _ = 1 := by rw [← m14, coe_moebius_mul_coe_zeta, hone]
  rw [mc,mul_right_comm,hinv,one_mul]
lemma m1c (f g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ)
    (hf₁ : f 1=1) (hf : ∀ j : ℕ,2≤j→f (p ^ j)=0) :
    (f*g) (p ^ (k+1))=g (p ^ (k+1))+f p*g (p ^ k):=by
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f a*g b),Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [pow_zero,hf₁,one_mul,Nat.div_one,zero_add]
  have hzero : ∑ j∈Finset.range k,f (p ^ (j+1+1))*g (p ^ (k+1) / p ^ (j+1+1))=0:=by
    exact Finset.sum_eq_zero (fun j _ => by rw [hf _ (by omega), zero_mul])
  rw [hzero,zero_add,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
  ac_rfl
lemma mH (W : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    mc W (p ^ (k+1)) =
      mb W (p ^ (k+1)) - mq p*mb W (p ^ k):=by
  unfold mc
  rw [m1c _ _ hp k]
  · rw [pmul_apply,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
    ring
  · rw [pmul_apply]
    simp [mq]
  · intro j hj
    rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
      Int.cast_zero,zero_mul]
lemma m2h (W : ℕ) : mb W 1=1 :=
  (m0q W).1
lemma m0j (W : ℕ) {p : ℕ} (hp : p.Prime) :
    mb W p=if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹:=by
  classical
  unfold mb
  change (if Squarefree p∧p.Coprime W then (↑p.totient : ℝ)⁻¹ else 0)=_
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  by_cases h : p ∣ W
  · simp only [if_pos h,if_neg (fun hc : Squarefree p∧p.Coprime W =>
      (hp.coprime_iff_not_dvd.mp hc.2) h)]
  · rw [if_neg h,if_pos ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma m01 (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2≤k) :
    mb W (p ^ k)=0:=by
  have hsf : ¬ Squarefree (p ^ k):=by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    exact fun h => by omega
  simp [mb,hsf]
lemma m02 (W : ℕ) {p : ℕ} (hp : p.Prime) :
    mc W p =
      if p ∣ W then - (p : ℝ)⁻¹ else ((p : ℝ)*((p : ℝ) - 1))⁻¹:=by
  have h:=mH W hp 0
  simp only [pow_zero,zero_add,pow_one] at h
  rw [h,m2h,mul_one,m0j W hp]
  change (if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹) - (p : ℝ)⁻¹=_
  by_cases hd : p ∣ W
  · simp [hd]
  · rw [if_neg hd,if_neg hd]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha : (p : ℝ) ≠ 0 := by linarith
    have hb : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
lemma mT (W : ℕ) {p : ℕ} (hp : p.Prime) :
    mc W (p ^ 2) =
      if p ∣ W then 0 else - ((p : ℝ)*((p : ℝ) - 1))⁻¹:=by
  rw [show (2 : ℕ) = 1 + 1 by rfl, mH W hp,
    m01 W hp (by decide), pow_one, m0j W hp]
  change 0 - (p : ℝ)⁻¹*(if p ∣ W then 0 else ((p : ℝ) - 1)⁻¹)=_
  by_cases hd : p ∣ W <;> simp [hd,mul_comm]
lemma mO (W : ℕ) {p k : ℕ}
    (hp : p.Prime) (hk : 3≤k) : mc W (p ^ k)=0:=by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [mH W hp, m01 W hp (by omega),
    m01 W hp (by omega), mul_zero, sub_zero]
lemma mY {f : ℕ→ℝ} {p : ℕ}
    (hf : ∀ k,3≤k→f (p ^ k)=0) :
    Summable (fun k : ℕ => f (p ^ k)) ∧
    (∑' k : ℕ,f (p ^ k))=f 1+f p+f (p ^ 2):=by
  have hzero : ∀ k ∉ Finset.range 3,f (p ^ k)=0 :=
    fun k hk => hf k (by simpa using hk)
  refine ⟨summable_of_ne_finset_zero hzero,?_⟩
  rw [tsum_eq_sum hzero]
  simp [Finset.sum_range_succ]
lemma m07 (W : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ,mc W (p ^ k)) =
      if p ∣ W then 1 - (p : ℝ)⁻¹ else 1:=by
  rw [(mY (fun _ hk => mO W hp hk)).2,
    (mS W).1,m02 W hp,mT W hp]
  by_cases hd : p ∣ W <;> simp [hd,sub_eq_add_neg]
lemma m0S {f : ℕ→ℝ} (hf₀ : f 0=0) (hf₁ : f 1=1)
    (hf : ∀ n,0≤f n) (hmul : ∀ {m n},m.Coprime n→f (m*n)=f m*f n)
    {b : ℕ→ℝ} (hb : ∀ n,0≤b n) (hbs : Summable b)
    (hs : ∀ p : ℕ,p.Prime→Summable (fun k : ℕ => f (p ^ k)))
    (hle : ∀ p : ℕ,p.Prime→(∑' k : ℕ,f (p ^ k))≤1+b p) :
    Summable f:=by
  classical
  refine summable_of_sum_range_le hf (c:=Real.exp (∑' p,b p)) fun N => ?_
  obtain ⟨hsm,hsum⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf₁ (fun {m n} h => hmul h) (fun {p} hp => by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using hs p hp) N
  have hsub : Summable (fun n : N.smoothNumbers => f n):=hsm.of_norm
  let S:=(Finset.range N).erase 0
  let e : {n // n∈S} ↪ N.smoothNumbers :=
    ⟨fun n => ⟨n,Nat.mem_smoothNumbers_of_lt
      (Nat.pos_of_ne_zero (Finset.mem_erase.mp n.2).1)
      (zc.mp (Finset.mem_of_mem_erase n.2))⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : N.smoothNumbers => (z : ℕ)) h)⟩
  have hS : ∑ n∈S,f n=∑ n∈S.attach.map e,f n:=by
    rw [Finset.sum_map]
    exact (Finset.sum_attach S f).symm
  have he : ∑ n∈Finset.range N,f n=∑ n∈S,f n:=by
    change _=∑ n∈(Finset.range N).erase 0,f n
    by_cases hN : 0∈Finset.range N
    · rw [← Finset.sum_erase_add _ f hN,hf₀,add_zero]
    · rw [Finset.erase_eq_of_notMem hN]
  rw [he,hS]
  calc
    ∑ n∈S.attach.map e,f n≤∑' n : N.smoothNumbers,f n :=
      hsub.sum_le_tsum _ (fun n _ => hf n)
    _=∏ p∈N.primesBelow,∑' k : ℕ,f (p ^ k):=hsum.tsum_eq
    _≤∏ p∈N.primesBelow,Real.exp (b p):=by
      refine Finset.prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
      exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
    _ = Real.exp (∑ p ∈ N.primesBelow, b p) := by rw [Real.exp_sum]
    _≤Real.exp (∑' p,b p):=Real.exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _ => hb p)
noncomputable def m6 (W n : ℕ) : ℝ :=
  |mc W n|*(n : ℝ) ^ (1 / 4 : ℝ)
lemma m1l (W n : ℕ) : 0≤m6 W n :=
  mul_nonneg (abs_nonneg _) (zg (z6 n) _)
lemma m0w (W : ℕ) : m6 W 1=1:=by
  simp [m6,(mS W).1]
lemma m1D (W : ℕ) {a b : ℕ} (h : a.Coprime b) :
    m6 W (a*b)=m6 W a*m6 W b:=by
  rw [m6,m6,m6,
    (mS W).2 h,abs_mul,Nat.cast_mul,
    Real.mul_rpow (z6 a) (z6 b)]
  ring
lemma mZ (W : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 3≤k) :
    m6 W (p ^ k)=0:=by
  simp [m6,mO W hp hk]
lemma m0x {W : ℕ} (hW : 0<W) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ,m6 W (p ^ k)) ≤
      1+max 4 (W : ℝ)*(p : ℝ) ^ (-3 / 2 : ℝ):=by
  rw [(mY (fun _ hk => mZ W hp hk)).2,
    m0w]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have ha : (0 : ℝ) < p - 1 := by linarith
  have hpow : (p : ℝ) ^ (1 / 4 : ℝ)≤(p : ℝ) ^ (1 / 2 : ℝ) :=
    z3 hp1 (by norm_num)
  have hsq : (((p ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)=(p : ℝ) ^ (1 / 2 : ℝ):=by
    rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul hp0.le]
    norm_num
  have hnn : 0≤(p : ℝ) ^ (-3 / 2 : ℝ):=zg hp0.le _
  by_cases hd : p ∣ W
  · simp only [m6,m02 W hp,mT W hp,
      if_pos hd,abs_neg,abs_of_pos (inv_pos.mpr hp0),abs_zero,zero_mul,add_zero]
    have hpW : (p : ℝ) ≤ W := by exact_mod_cast Nat.le_of_dvd hW hd
    have he : (p : ℝ)⁻¹*(p : ℝ) ^ (1 / 2 : ℝ)=(p : ℝ)*(p : ℝ) ^ (-3 / 2 : ℝ):=by
      conv_lhs => rw [← Real.rpow_neg_one,← Real.rpow_add hp0]
      rw [show (-1 : ℝ) + 1 / 2 = 1 + -3 / 2 by norm_num, Real.rpow_add hp0, Real.rpow_one]
    have h:=(z0 hpow (inv_nonneg.mpr hp0.le)).trans
      (he.trans_le (z1 (hpW.trans (le_max_right (4 : ℝ) _)) hnn))
    linarith
  · rw [show m6 W p =
        ((p : ℝ)*((p : ℝ) - 1))⁻¹*(p : ℝ) ^ (1 / 4 : ℝ) by
      rw [m6,m02 W hp,if_neg hd,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
    rw [show m6 W (p ^ 2) =
        ((p : ℝ)*((p : ℝ) - 1))⁻¹*(p : ℝ) ^ (1 / 2 : ℝ) by
      rw [m6,mT W hp,if_neg hd,abs_neg,
        abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)),hsq]]
    have hden : ((p : ℝ)*((p : ℝ) - 1))⁻¹≤2*((p : ℝ) ^ 2)⁻¹:=by
      rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
      nlinarith [mul_nonneg hp0.le (show 0 ≤ (p : ℝ) - 2 by linarith)]
    have he : ((p : ℝ) ^ 2)⁻¹*(p : ℝ) ^ (1 / 2 : ℝ)=(p : ℝ) ^ (-3 / 2 : ℝ):=by
      rw [← Real.rpow_natCast,← Real.rpow_neg hp0.le,← Real.rpow_add hp0]
      norm_num
    have key:=z1 hden (zg hp0.le (1 / 2 : ℝ))
    rw [mul_assoc,he] at key
    have hsmall:=z0 hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
    have hmax:=z1 (le_max_left (4 : ℝ) (W : ℝ)) hnn
    linarith
lemma m15 {W : ℕ} (hW : 0<W) :
    Summable (m6 W):=by
  apply m0S (by simp [m6]) (m0w W)
    (m1l W) (fun h => m1D W h)
    (b:=fun p : ℕ => max 4 (W : ℝ)*(p : ℝ) ^ (-3 / 2 : ℝ))
  · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
      (zg (z6 n) _)
  · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  · exact fun _ hp => (mY
      (fun _ hk => mZ W hp hk)).1
  · exact fun _ hp => m0x hW hp
lemma m03 {W : ℕ} (hW : 0<W) :
    Summable (fun n : ℕ => |mc W n|*(1+Real.log n)):=by
  refine ((m15 hW).mul_left 5).of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (by linarith [Real.log_natCast_nonneg n])) ?_
  intro n
  by_cases hn : n=0
  · subst n
    simp [m6]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hr := z3 hn1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  rw [Real.rpow_zero] at hr
  have hl := Real.log_natCast_le_rpow_div n (show (0 : ℝ) < 1 / 4 by norm_num)
  unfold m6
  rw [mul_left_comm]
  exact z0 (by linarith) (abs_nonneg _)
lemma m00 {W : ℕ} (hW : 0<W) :
    Summable (fun n : ℕ => ‖mc W n‖):=by
  refine (m03 hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs]
  conv_lhs => rw [← mul_one |mc W n|]
  exact z0 (by linarith [Real.log_natCast_nonneg n]) (abs_nonneg _)
lemma m0T {W : ℕ} (hW : 0<W) :
    ∏ p∈W.primeFactors,(1 - (p : ℝ)⁻¹)=(W.totient : ℝ) / W:=by
  have hprod : (0 : ℝ)<∏ p∈W.primeFactors,(p : ℝ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp))
  have hcast : (W.totient : ℝ)*(∏ p∈W.primeFactors,(p : ℝ)) =
      W*∏ p∈W.primeFactors,((p - 1 : ℕ) : ℝ):=by
    rw [← Nat.cast_prod,← Nat.cast_prod,← Nat.cast_mul,← Nat.cast_mul,
      Nat.totient_mul_prod_primeFactors]
  calc
    ∏ p∈W.primeFactors,(1 - (p : ℝ)⁻¹) =
        ∏ p∈W.primeFactors,((p - 1 : ℕ) : ℝ) / (p : ℝ):=by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
      have hp0 : (p : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
    _=(W.totient : ℝ) / W:=by
      rw [Finset.prod_div_distrib]
      exact (div_eq_div_iff hprod.ne' (Nat.cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])
open Filter
open scoped Topology
lemma m1E {W : ℕ} (hW : 0<W) :
    (∑' n : ℕ,mc W n)=(W.totient : ℝ) / W:=by
  have ht:=(mS W).eulerProduct (m00 hW)
  have he : (fun N : ℕ => ∏ p∈N.primesBelow,∑' k : ℕ,mc W (p ^ k))
      =ᶠ[atTop] (fun _ => (W.totient : ℝ) / W):=by
    filter_upwards [eventually_gt_atTop W] with N hN
    rw [← m0T hW]
    have hsub : W.primeFactors⊆N.primesBelow:=by
      intro p hp
      obtain ⟨hpp,hd,_⟩:=Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_dvd hW hd).trans_lt hN,hpp⟩
    calc
      ∏ p∈N.primesBelow,∑' k : ℕ,mc W (p ^ k) =
          ∏ p∈W.primeFactors,∑' k : ℕ,mc W (p ^ k):=by
        symm
        refine Finset.prod_subset hsub (fun p hp hpW => ?_)
        have hpp:=Nat.prime_of_mem_primesBelow hp
        rw [m07 W hpp,
          if_neg (fun hd => hpW (Nat.mem_primeFactors.mpr ⟨hpp,hd,hW.ne'⟩))]
      _=_:=Finset.prod_congr rfl (fun p hp => by
        obtain ⟨hpp,hd,_⟩:=Nat.mem_primeFactors.mp hp
        rw [m07 W hpp,if_pos hd])
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma m25 (N : ℕ) :
    ∑ n∈Finset.Ioc 0 N,mq n=(harmonic N : ℝ):=by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rfl
lemma m1F {x : ℝ} (hx : 1≤x) {n : ℕ} (hn : 0<n) :
    |(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - Real.log x|≤1+Real.log n:=by
  have hn' : (0 : ℝ)<n:=Nat.cast_pos.mpr hn
  by_cases h : 1≤x / (n : ℝ)
  · have hlo := log_le_harmonic_floor (x / (n : ℝ)) (by positivity)
    have hhi:=harmonic_floor_le_one_add_log (x / (n : ℝ)) h
    rw [Real.log_div (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
    rw [abs_le]
    constructor <;> linarith [Real.log_natCast_nonneg n]
  · have hdiv : x / (n : ℝ)<1:=lt_of_not_ge h
    have hfloor : ⌊x / (n : ℝ)⌋₊ = 0:=Nat.floor_eq_zero.mpr hdiv
    have hle : x≤(n : ℝ):=by
      have:=(div_lt_iff₀ hn').mp hdiv
      linarith
    simp only [hfloor,harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    linarith [Real.log_le_log (by positivity : 0 < x) hle]
lemma m0I {W : ℕ} (hW : 0<W) :
    ∃ C : ℝ,∀ x : ℝ,1≤x →
      |(∑ d∈Finset.Ioc 0 ⌊x⌋₊,mb W d) -
        (W.totient : ℝ) / W*Real.log x|≤C:=by
  let g:=mc W
  have hg:=m03 hW
  refine ⟨∑' n : ℕ,|g n|*(1+Real.log n),fun x hx => ?_⟩
  let F : ℕ→ℝ:=fun n => g n*(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
  have hz : ∀ n ∉ Finset.Ioc 0 ⌊x⌋₊,F n=0:=by
    intro n hn
    by_cases hn₀ : n=0
    · simp [F,g,hn₀]
    · have hgt : ⌊x⌋₊ < n:=by
        have:=Nat.pos_of_ne_zero hn₀
        simp only [zb] at hn
        omega
      have hlt := (Nat.floor_lt (by positivity : 0 ≤ x)).mp hgt
      have hdiv : x / (n : ℝ)<1:=by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₀)),one_mul]
        exact hlt
      simp [F,Nat.floor_eq_zero.mpr hdiv]
  have he : (∑ d∈Finset.Ioc 0 ⌊x⌋₊,mb W d)=∑' n,F n:=by
    rw [tsum_eq_sum hz,← m0O W,sum_Ioc_mul_eq_sum_sum]
    refine z4 rfl (fun n _ => ?_)
    change _=g n*(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ)
    rw [m25,Nat.floor_div_natCast]
  have hsum:=(m00 hW).of_norm.mul_right (Real.log x)
  rw [he,← m1E hW,← tsum_mul_right]
  rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
  have hpoint : ∀ n : ℕ,
      ‖F n - g n*Real.log x‖≤|g n|*(1+Real.log n):=by
    intro n
    rw [Real.norm_eq_abs]
    change |g n*(harmonic ⌊x / (n : ℝ)⌋₊ : ℝ) - g n*Real.log x|≤_
    rw [← mul_sub,abs_mul]
    by_cases hn : n=0
    · simp [g,hn]
    exact z0 (m1F hx (Nat.pos_of_ne_zero hn)) (abs_nonneg _)
  have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)
lemma m1W {N d : ℕ} (hd : 0<d) (hdN : d≤N) :
    (N : ℝ) / (d : ℝ)≤2*((N / d : ℕ) : ℝ):=by
  have hd' : (0 : ℝ)<d:=Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd']
  have hq : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdN)
  have hdq : d ≤ N / d * d := by simpa using Nat.mul_le_mul_right d hq
  have hmod:=Nat.mod_lt N hd
  have hdecomp:=Nat.div_add_mod N d
  have hle : N≤2*(N / d*d):=by
    rw [mul_comm d (N / d)] at hdecomp
    omega
  exact_mod_cast (show N ≤ 2 * (N / d) * d by rwa [mul_assoc])
lemma m16 (N : ℕ) (hN : 0<N) :
    ∑ p∈(Finset.Ioc 0 N).filter Nat.Prime,Real.log p / (p : ℝ)≤2*Real.log N:=by
  classical
  have he : ∑ d∈Finset.Ioc 0 N,vonMangoldt d*((N / d : ℕ) : ℝ) =
      ∑ n∈Finset.Ioc 0 N,Real.log n:=by
    rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
    rfl
  have hN' : (0 : ℝ)<N:=Nat.cast_pos.mpr hN
  apply le_of_mul_le_mul_left (a:=(N : ℝ)) _ hN'
  rw [Finset.mul_sum]
  calc
    ∑ p∈(Finset.Ioc 0 N).filter Nat.Prime,(N : ℝ)*(Real.log p / (p : ℝ)) ≤
        ∑ d∈Finset.Ioc 0 N,2*(vonMangoldt d*((N / d : ℕ) : ℝ)):=by
      refine (z5 (fun p hp => ?_)).trans
        (z2 (Finset.filter_subset _ _) (fun d _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (z6 _))))
      obtain ⟨hpd,hprime⟩:=z8.mp hp
      rw [← mul_div_assoc,mul_comm (N : ℝ),mul_div_assoc,← vonMangoldt_apply_prime hprime]
      have h:=z0
        (m1W hprime.pos (zb.mp hpd).2) (vonMangoldt_nonneg (n:=p))
      simpa only [mul_left_comm (vonMangoldt p) 2] using h
    _ = 2 * ∑ n ∈ Finset.Ioc 0 N, Real.log n := by rw [← Finset.mul_sum, he]
    _≤(N : ℝ)*(2*Real.log N):=by
      have h:=z5 (s:=Finset.Ioc 0 N) (g:=fun _ => Real.log N)
        (fun n hn => Real.log_le_log (Nat.cast_pos.mpr (zb.mp hn).1)
          (Nat.cast_le.mpr (zb.mp hn).2))
      simp only [Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h
      linarith
lemma m1O {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w L : ι→ℝ) (hw : ∀ i∈S,0≤w i) :
    ∑ t∈S.powerset,(∏ i∈t,w i)*(∑ i∈t,L i) =
      (∏ i∈S,(1+w i))*∑ i∈S,w i*L i / (1+w i):=by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_powerset_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    have hins : ∀ t∈S.powerset,
        (∏ i∈insert a t,w i)*(∑ i∈insert a t,L i) =
          w a*((∏ i∈t,w i)*(∑ i∈t,L i))+w a*L a*(∏ i∈t,w i):=by
      intro t ht
      have hat : a ∉ t:=fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.prod_insert hat,Finset.sum_insert hat]
      ring
    rw [z4 rfl hins,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)),← Finset.prod_one_add]
    have hn : 1 + w a ≠ 0 := by linarith [hw a (Finset.mem_insert_self a S)]
    have hcancel : (1+w a)*(w a*L a / (1+w a))=w a*L a:=by
      field_simp
    conv_rhs =>
      rw [mul_comm (1+w a) (∏ i∈S,(1+w i)),mul_assoc,mul_add,hcancel]
    ring
lemma m0g {W : ℕ} {s : Finset ℕ}
    (hprime : ∀ p∈s,p.Prime) (hW : ∀ p∈s,¬ p ∣ W) :
    mb W (∏ p∈s,p)=∏ p∈s,((p : ℝ) - 1)⁻¹:=by
  rw [(m0q W).map_prod_of_prime s hprime]
  exact Finset.prod_congr rfl (fun p hp => by
    rw [m0j W (hprime p hp),if_neg (hW p hp)])
lemma m1P {W : ℕ} {T : Finset ℕ}
    (hp : ∀ p∈T,p.Prime) (hc : ∀ p∈T,¬ p ∣ W) {x : ℝ} :
    ∑ s∈T.powerset.filter (fun s : Finset ℕ => (∏ p∈s,(p : ℝ))≤x),
        ∏ p∈s,((p : ℝ) - 1)⁻¹ ≤
      ∑ d∈Finset.Ioc 0 ⌊x⌋₊,mb W d:=by
  classical
  let S:=T.powerset.filter (fun s : Finset ℕ => (∏ p∈s,(p : ℝ))≤x)
  let g : Finset ℕ→ℕ:=fun s => ∏ p∈s,p
  have hprime : ∀ s∈S,∀ p∈s,p.Prime :=
    fun s hs p hps => hp p (Finset.mem_powerset.mp (z8.mp hs).1 hps)
  have hg : Set.InjOn g S:=by
    intro s hs t ht he
    simpa only [g,Nat.primeFactors_prod (hprime s hs),Nat.primeFactors_prod (hprime t ht)]
      using congrArg Nat.primeFactors he
  have hsub : S.image g⊆Finset.Ioc 0 ⌊x⌋₊ := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨s, hs, rfl⟩
    refine zb.mpr ⟨Finset.prod_pos (fun p hp => (hprime s hs p hp).pos),Nat.le_floor ?_⟩
    rw [show g s=∏ p∈s,p from rfl,Nat.cast_prod]
    exact (z8.mp hs).2
  calc
    _=∑ s∈S,mb W (g s):=by
      refine z4 rfl (fun s hs => ?_)
      exact (m0g (hprime s hs) (fun p hp =>
        hc p (Finset.mem_powerset.mp (z8.mp hs).1 hp))).symm
    _=∑ a∈S.image g,mb W a:=(Finset.sum_image hg).symm
    _≤_:=z2 hsub (fun n _ _ => by
      change 0≤if Squarefree n∧n.Coprime W then (n.totient : ℝ)⁻¹ else 0
      split <;> positivity)
lemma m0u {W : ℕ} (hW : 0<W) :
    ∃ C : ℝ,∀ R : ℝ,2≤R →
      ∏ p∈((Finset.Ioc 0 ⌊R⌋₊).filter fun p => p.Prime∧¬ p ∣ W),
          (1+((p : ℝ) - 1)⁻¹) ≤
        8*((W.totient : ℝ) / W)*Real.log R+C:=by
  classical
  obtain ⟨C,hC⟩:=m0I hW
  refine ⟨2*C,fun R hR => ?_⟩
  let T:=(Finset.Ioc 0 ⌊R⌋₊).filter fun p => p.Prime∧¬ p ∣ W
  let w : ℕ→ℝ:=fun p => ((p : ℝ) - 1)⁻¹
  let A:=∏ p∈T,(1+w p)
  let weight : Finset ℕ→ℝ:=fun s => ∏ p∈s,w p
  let value : Finset ℕ→ℝ:=fun s => ∏ p∈s,(p : ℝ)
  have hp : ∀ p∈T,p.Prime:=fun p hp => (z8.mp hp).2.1
  have hc : ∀ p∈T,¬ p ∣ W:=fun p hp => (z8.mp hp).2.2
  have hw : ∀ p∈T,0≤w p:=by
    intro p h
    have h' : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    exact inv_nonneg.mpr (by linarith)
  have hA : 0 ≤ A := Finset.prod_nonneg (fun p h => by linarith [hw p h])
  have hAeq : ∑ s∈T.powerset,weight s=A:=(Finset.prod_one_add T).symm
  have hm : ∑ s∈T.powerset,weight s*Real.log (value s) =
      A*∑ p∈T,Real.log p / (p : ℝ):=by
    calc
      _=∑ s∈T.powerset,weight s*(∑ p∈s,Real.log p):=by
        refine z4 rfl (fun s hs => ?_)
        rw [Real.log_prod (fun p h => Nat.cast_ne_zero.mpr
          (hp p (Finset.mem_powerset.mp hs h)).ne_zero)]
      _=A*∑ p∈T,w p*Real.log p / (1+w p) :=
        m1O T w (fun p => Real.log p) hw
      _=_:=by
        congr 1
        refine z4 rfl (fun p h => ?_)
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
        change ((p : ℝ) - 1)⁻¹*Real.log p / (1+((p : ℝ) - 1)⁻¹)=_
        have he : 1+((p : ℝ) - 1)⁻¹=p / ((p : ℝ) - 1):=by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
          ring
        rw [he]
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hprimeSum : ∑ p∈T,Real.log p / (p : ℝ)≤2*Real.log R:=by
    have hN1 : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hs : T⊆(Finset.Ioc 0 ⌊R⌋₊).filter Nat.Prime :=
      fun p h => z8.mpr ⟨Finset.mem_of_mem_filter p h,hp p h⟩
    exact (z2 hs (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (z6 _))).trans
      ((m16 ⌊R⌋₊ hN1).trans (z0
        (Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.floor_le (by linarith))) (by norm_num)))
  let bad:=T.powerset.filter (fun s => ¬ value s≤R ^ 4)
  have hbad : ∑ s∈bad,weight s≤A / 2:=by
    have hh : (4*Real.log R)*∑ s∈bad,weight s≤A*(2*Real.log R):=by
      rw [Finset.mul_sum]
      calc
        _≤∑ s∈bad,weight s*Real.log (value s):=by
          refine z5 (fun s hs => ?_)
          obtain ⟨hS,hlt⟩:=z8.mp hs
          have hlt':=lt_of_not_ge hlt
          have hpow : 0 < R ^ (4 : ℕ) := by positivity
          have hle:=Real.log_le_log hpow hlt'.le
          rw [Real.log_pow] at hle
          rw [mul_comm (4*Real.log R)]
          exact z0 hle
            (Finset.prod_nonneg (fun p hp => hw p (Finset.mem_powerset.mp hS hp)))
        _≤∑ s∈T.powerset,weight s*Real.log (value s):=by
          refine z2 (Finset.filter_subset _ _) (fun s hs _ => ?_)
          have hsT:=Finset.mem_powerset.mp hs
          refine mul_nonneg (Finset.prod_nonneg (fun p hp => hw p (hsT hp))) (Real.log_nonneg ?_)
          exact Finset.one_le_prod (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
        _≤_:=hm.trans_le (z0 hprimeSum hA)
    apply le_of_mul_le_mul_left (a := 4 * Real.log R) _ (by positivity)
    calc _ ≤ _ := hh
         _ = _ := by ring
  have hsplit : (∑ s∈T.powerset.filter (fun s => value s≤R ^ 4),weight s) +
      (∑ s∈bad,weight s)=A:=by
    rw [show bad=T.powerset.filter (fun s => ¬ value s≤R ^ 4) from rfl,
      Finset.sum_filter_add_sum_filter_not,hAeq]
  have hpow : (1 : ℝ) ≤ R ^ (4 : ℕ) := one_le_pow₀ (by linarith)
  have hsmall:=m1P (W:=W) (x:=R ^ 4) hp hc
  change (∑ s∈T.powerset.filter (fun s => value s≤R ^ 4),weight s)≤_ at hsmall
  have hmain:=(abs_le.mp (hC (R ^ (4 : ℕ)) hpow)).2
  rw [Real.log_pow] at hmain
  change A≤_
  linarith only [hbad,hsplit,hsmall,hmain]
lemma m1X {ι : Type*} (s : Finset ι) (f g : ι→ℝ) :
    |(∏ i∈s,f i) - ∏ i∈s,g i| ≤
      (∏ i∈s,(|g i|+|f i - g i|)) - ∏ i∈s,|g i|:=by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.prod_insert ha,Finset.prod_insert ha]
    let D:=(∏ i∈s,(|g i|+|f i - g i|)) - ∏ i∈s,|g i|
    have hD : 0≤D:=(abs_nonneg _).trans ih
    have ha' : |f a|≤|g a|+|f a - g a|:=by
      have h:=abs_add_le (g a) (f a - g a)
      rwa [show g a + (f a - g a) = f a by ring] at h
    have hcalc : f a*(∏ i∈s,f i) - g a*(∏ i∈s,g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * (∏ i ∈ s, g i) := by ring
    rw [hcalc]
    calc
      _≤|f a*((∏ i∈s,f i) - ∏ i∈s,g i)| +
          |(f a - g a)*(∏ i∈s,g i)|:=abs_add_le _ _
      _≤(|g a|+|f a - g a|)*D+|f a - g a|*(∏ i∈s,|g i|):=by
        rw [abs_mul,abs_mul,Finset.abs_prod]
        exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
      _ = _ := by unfold D; ring
lemma m1Y {ι : Type*} (s : Finset ι) (b δ : ι→ℝ)
    (hb : ∀ i∈s,1≤b i) (hδ : ∀ i∈s,0≤δ i) :
    (∏ i∈s,(b i+δ i)) - ∏ i∈s,b i ≤
      (∏ i∈s,b i)*(Real.exp (∑ i∈s,δ i) - 1):=by
  apply sub_le_iff_le_add.mpr
  rw [mul_sub,mul_one,sub_add_cancel,Real.exp_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i hi => by linarith [hb i hi, hδ i hi]) (fun i hi => ?_)
  calc
    b i + δ i ≤ b i * (1 + δ i) := by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
    _≤b i*Real.exp (δ i):=z0
      (by simpa [add_comm] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])
lemma m0U {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι→Type*} [∀ i,Fintype (α i)] (f g : ∀ i,α i→ℝ)
    (w : (∀ i,α i)→ℝ) (C : ℝ) (hC₀ : 0≤C) (hC : ∀ a,|w a|≤C)
    (b δ : ι→ℝ) (hb : ∀ i,b i=∑ a : α i,|g i a|)
    (hδ : ∀ i,δ i=∑ a : α i,|f i a - g i a|) (hb₁ : ∀ i,1≤b i) :
    |(∑ a : ∀ i,α i,w a*∏ i,f i (a i)) -
      ∑ a : ∀ i,α i,w a*∏ i,g i (a i)| ≤
      C*(∏ i,b i)*(Real.exp (∑ i,δ i) - 1):=by
  classical
  let u : (∀ i,α i)→ℝ:=fun a =>
    (∏ i,(|g i (a i)|+|f i (a i) - g i (a i)|)) - ∏ i,|g i (a i)|
  have hu : ∀ a,|(∏ i,f i (a i)) - ∏ i,g i (a i)|≤u a :=
    fun a => m1X Finset.univ (fun i => f i (a i)) (fun i => g i (a i))
  have htail : ∑ a : ∀ i,α i,u a≤(∏ i,b i)*(Real.exp (∑ i,δ i) - 1):=by
    simp only [u,Finset.sum_sub_distrib]
    rw [← Fintype.prod_sum (fun i (a : α i) => |g i a|+|f i a - g i a|),
      ← Fintype.prod_sum (fun i (a : α i) => |g i a|)]
    simp only [Finset.sum_add_distrib,← hb,← hδ]
    exact m1Y _ _ _ (fun i _ => hb₁ i)
      (fun i _ => hδ i ▸ zf (fun _ _ => abs_nonneg _))
  rw [← Finset.sum_sub_distrib]
  calc
    _≤∑ a : ∀ i,α i,|w a*(∏ i,f i (a i)) - w a*(∏ i,g i (a i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ a : ∀ i,α i,C*u a:=by
      refine z5 (fun a _ => ?_)
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
    _ ≤ _ := by rw [← Finset.mul_sum, mul_assoc]; exact z0 htail hC₀
lemma m2c (D n : ℕ) (hD : 0<D) :
    ∑ j∈Finset.range n,((D+j+1 : ℕ) : ℝ)⁻¹ ^ 2≤(D : ℝ)⁻¹:=by
  have hstrong : ∑ j∈Finset.range n,((D+j+1 : ℕ) : ℝ)⁻¹ ^ 2 ≤
      (D : ℝ)⁻¹ - ((D+n : ℕ) : ℝ)⁻¹:=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ha : (0 : ℝ) < ((D + n : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((D + n + 1 : ℕ) : ℝ) := by positivity
      have he : ((D+n : ℕ) : ℝ)⁻¹ - ((D+n+1 : ℕ) : ℝ)⁻¹ =
          ((D+n : ℕ) : ℝ)⁻¹*((D+n+1 : ℕ) : ℝ)⁻¹:=by
        field_simp
        push_cast
        ring
      have hmono : ((D+n+1 : ℕ) : ℝ)⁻¹≤((D+n : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ ha (Nat.cast_le.mpr (Nat.le_succ _))
      have hstep:=z1 hmono (inv_nonneg.mpr hb.le)
      rw [← he,← sq] at hstep
      rw [show D + (n + 1) = D + n + 1 by omega]
      exact (add_le_add ih hstep).trans_eq (by ring)
  exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (z6 _)))
def mj {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) : Finset ι :=
  m.elim a (fun i => a.erase i)
lemma m0J {ι : Type*} [DecidableEq ι] (m : Option ι) (a : Finset ι) :
    mj m a⊆a:=by
  cases m with
  | none => exact Finset.Subset.rfl
  | some i => exact Finset.erase_subset _ _
noncomputable def mv {ι : Type*} [DecidableEq ι]
    (p : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if ab.1.card≤1∧ab.2.card≤1 then
    let a:=mj m ab.1
    let b:=mj m ab.2
    let q:=m.elim p (fun _ => p - 1)
    ((p - 1)⁻¹) ^ (ab.1.card+ab.2.card) *
      (1+(p ^ 2*(a ∩ b).card - p*(a.card+b.card : ℕ)) / q)
  else 0
noncomputable def ml {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (ab : Finset ι × Finset ι) : ℝ :=
  if mj m ab.1=mj m ab.2 then
    w ^ (ab.1.card+ab.2.card - (mj m ab.1).card)
  else 0
lemma m17 {ι : Type*} [DecidableEq ι]
    {p : ℝ} (hp : 3≤p) (m : Option ι) (ab : Finset ι × Finset ι) :
    |mv p m ab - ml ((p - 1)⁻¹) m ab| ≤
      2*(((p - 1)⁻¹) ^ (2 : ℕ)):=by
  obtain ⟨a,b⟩:=ab
  let w:=(p - 1)⁻¹
  let a':=mj m a
  let b':=mj m b
  let q:=m.elim p (fun _ => p - 1)
  have hq : 0 < q := by cases m <;> dsimp [q] <;> linarith
  have hw₀ : 0 < w := inv_pos.mpr (by linarith)
  have hw₁ : w ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha : a'.card≤a.card:=Finset.card_le_card (m0J _ _)
  have hb : b'.card≤b.card:=Finset.card_le_card (m0J _ _)
  have hia : (a' ∩ b').card≤a'.card:=Finset.card_le_card Finset.inter_subset_left
  have hib : (a' ∩ b').card≤b'.card:=Finset.card_le_card Finset.inter_subset_right
  have hsquare : 0≤w ^ 2:=sq_nonneg w
  change |(if a.card≤1∧b.card≤1 then
      w ^ (a.card+b.card) *
        (1+(p ^ 2*(a' ∩ b').card - p*(a'.card+b'.card : ℕ)) / q)
      else 0) -
    (if a'=b' then w ^ (a.card+b.card - a'.card) else 0)|≤2*w ^ 2
  by_cases hvalid : a.card≤1∧b.card≤1
  · rw [if_pos hvalid]
    obtain hzero | hone | htwo : a'.card+b'.card=0∨a'.card+b'.card=1 ∨
        a'.card + b'.card = 2 := by omega
    · have ha₀ : a'.card = 0 := by omega
      have hb₀ : b'.card = 0 := by omega
      have he : a'=b':=(Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
      have hi : (a' ∩ b').card = 0 := by omega
      rw [hzero,hi,if_pos he,ha₀]
      simp only [Nat.cast_zero,mul_zero,sub_self,zero_div,add_zero,mul_one,Nat.sub_zero,abs_zero]
      linarith only [hsquare]
    · have hi : (a' ∩ b').card = 0 := by omega
      have he : a' ≠ b' := by intro he; rw [he] at hone; omega
      simp only [hone,hi,Nat.cast_one,Nat.cast_zero,mul_zero,mul_one,zero_sub,
        if_neg he,sub_zero,abs_mul,abs_of_pos (pow_pos hw₀ _)]
      have hcoef : |1 + -p / q|≤w:=by
        cases m with
        | none => dsimp [q]; rw [neg_div, div_self (by linarith), add_neg_cancel, abs_zero]; exact hw₀.le
        | some i =>
          change |1 + -p / (p - 1)|≤(p - 1)⁻¹
          have heq : 1 + -p / (p - 1) = - (p - 1)⁻¹:=by
            field_simp [show p - 1 ≠ 0 by linarith]
            ring
          rw [heq,abs_neg,abs_of_pos hw₀]
      have hexp : 2 ≤ a.card + b.card + 1 := by omega
      calc
        _ ≤ w ^ (a.card + b.card) * w := z0 hcoef (by positivity)
        _=w ^ (a.card+b.card+1):=(pow_succ _ _).symm
        _≤w ^ 2:=pow_le_pow_of_le_one hw₀.le hw₁ hexp
        _ ≤ _ := by linarith
    · have ha₁ : a'.card = 1 := by omega
      have hb₁ : b'.card = 1 := by omega
      have hab : a.card + b.card = 2 := by omega
      rw [htwo,hab,ha₁]
      norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
      by_cases he : a'=b'
      · have hi : (a' ∩ b').card = 1 := by rw [he, Finset.inter_self, hb₁]
        rw [if_pos he,hi,Nat.cast_one,mul_one]
        have hwi : w ^ 2*(p - 1)=w:=by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
        have heq : w ^ 2*(1+(p ^ 2 - p*2) / q) - w =
            w ^ 2*(1+(p ^ 2 - p*2) / q - (p - 1)):=by
          rw [mul_sub,hwi]
        rw [heq,abs_mul,abs_of_nonneg hsquare]
        have hcoef : |1+(p ^ 2 - p*2) / q - (p - 1)|≤1:=by
          cases m with
          | none =>
            have heq : 1+(p ^ 2 - p*2) / p - (p - 1)=0:=by
              field_simp [show p ≠ 0 by linarith]
              ring
            rw [show q = p by rfl, heq, abs_zero]; norm_num
          | some i =>
            have heq : 1+(p ^ 2 - p*2) / (p - 1) - (p - 1)=(p - 2) / (p - 1):=by
              field_simp [show p - 1 ≠ 0 by linarith]
              ring
            rw [show q = p - 1 by rfl, heq, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
            exact (div_le_one₀ (by linarith)).mpr (by linarith)
        exact (z0 hcoef hsquare).trans (by linarith)
      · have hi : (a' ∩ b').card=0:=by
          by_contra h
          have hi₁ : (a' ∩ b').card = 1 := by omega
          exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
            a'.card≤(a' ∩ b').card)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
              b'.card≤(a' ∩ b').card)))
        rw [if_neg he,hi,Nat.cast_zero,mul_zero,zero_sub,sub_zero,abs_mul,abs_of_nonneg hsquare]
        have hratio : 1≤p / q∧p / q≤3 / 2:=by
          have hlo : q ≤ p := by cases m <;> dsimp [q] <;> linarith
          have hhi : p ≤ 3 / 2 * q := by cases m <;> dsimp [q] <;> linarith
          exact ⟨(le_div_iff₀ hq).mpr (by simpa using hlo), (div_le_iff₀ hq).mpr hhi⟩
        have hcoef : |1 + -(p*2) / q|≤2:=by
          rw [neg_div,mul_comm p (2 : ℝ),mul_div_assoc,abs_le]
          constructor <;> linarith [hratio.1,hratio.2]
        simpa only [mul_comm (w ^ 2)] using z0 hcoef hsquare
  · rw [if_neg hvalid]
    by_cases he : a'=b'
    · have hexp : 2≤a.card+b.card - a'.card:=by
        rw [← he] at hb
        omega
      rw [if_pos he,zero_sub,abs_neg,abs_of_pos (pow_pos hw₀ _)]
      exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
    · rw [if_neg he,sub_zero,abs_zero]
      positivity
lemma m1Z {ι : Type*} [DecidableEq ι] {w : ℝ} (hw : 0≤w)
    (m : Option ι) (ab : Finset ι × Finset ι) : 0≤ml w m ab:=by
  unfold ml
  split
  · exact pow_nonneg hw _
  · exact le_rfl
lemma m0k {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ) :
    (∑ a : Finset ι,w ^ a.card)=(1+w) ^ Fintype.card ι:=by
  calc
    _=∑ a∈(Finset.univ : Finset ι).powerset,∏ _i∈a,w:=by
      simp only [Finset.powerset_univ,Finset.prod_const]
    _=∏ _i : ι,(1+w):=(Finset.prod_one_add _).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]
lemma m2n {ι : Type*} [DecidableEq ι] (i : ι) (a b : Finset ι) :
    b.erase i=a.erase i ↔ b=a.erase i∨b=insert i (a.erase i):=by
  constructor
  · intro h
    by_cases hi : i∈b
    · right
      rw [← h,Finset.insert_erase hi]
    · left
      simpa only [Finset.erase_eq_of_notMem hi] using h
  · rintro (h | h)
    · rw [h,Finset.erase_idem]
    · rw [h,Finset.erase_insert (Finset.notMem_erase _ _)]
lemma m26 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a : Finset ι) :
    (∑ b : Finset ι,ml w m (a,b)) =
      w ^ a.card*m.elim 1 (fun _ => 1+w):=by
  classical
  cases m with
  | none =>
    simp only [Option.elim_none,mul_one]
    rw [Finset.sum_eq_single a]
    · simp [ml,mj]
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · simp
  | some i =>
    let a₀:=a.erase i
    let a₁:=insert i a₀
    have h₀ : i ∉ a₀:=Finset.notMem_erase _ _
    have h₁ : i∈a₁:=Finset.mem_insert_self _ _
    have hne : a₀ ≠ a₁:=fun he => h₀ (he.symm ▸ h₁)
    have he₀ : a₀.erase i=a₀:=Finset.erase_eq_of_notMem h₀
    have he₁ : a₁.erase i=a₀:=Finset.erase_insert h₀
    have hcard : a₁.card=a₀.card+1:=Finset.card_insert_of_notMem h₀
    rw [← Finset.sum_subset (s₁ := {a₀,a₁}) (s₂:=Finset.univ) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
      change (if a₀=a₀.erase i then w ^ (a.card+a₀.card - a₀.card) else 0) +
        (if a₀=a₁.erase i then w ^ (a.card+a₁.card - a₀.card) else 0) =
        w ^ a.card*(1+w)
      rw [if_pos he₀.symm,if_pos he₁.symm,hcard,
        show a.card + (a₀.card + 1) - a₀.card = a.card + 1 by omega,
        Nat.add_sub_cancel,pow_succ,mul_add,mul_one]
    · intro b _ hb
      apply if_neg
      intro h
      have he : b.erase i=a.erase i:=h.symm
      exact hb (by simpa [a₀, a₁] using (m2n i a b).mp he)
lemma m2d {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℝ} (hw : 0≤w)
    (m : Option ι) :
    (∑ ab : Finset ι × Finset ι,|ml w m ab|) =
      (1+w) ^ (Fintype.card ι+m.elim 0 (fun _ => 1)):=by
  simp only [abs_of_nonneg (m1Z hw _ _),Fintype.sum_prod_type,
    m26,← Finset.sum_mul,m0k]
  cases m <;> simp [pow_succ]
lemma m0V {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 3≤p)
    (m : Option ι) :
    (∑ ab : Finset ι × Finset ι,|mv p m ab - ml ((p - 1)⁻¹) m ab|) ≤
      2*((Fintype.card (Finset ι × Finset ι) : ℕ) : ℝ)*((p - 1)⁻¹) ^ (2 : ℕ):=by
  calc
    _≤∑ _ab : Finset ι × Finset ι,2*((p - 1)⁻¹) ^ (2 : ℕ) :=
      z5 (fun ab _ => m17 hp m ab)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
lemma m1Q (D N : ℕ) (hD : 0<D) :
    (∑ j∈Finset.Ioc D N,((j : ℝ)⁻¹) ^ 2)≤(D : ℝ)⁻¹:=by
  have he : (∑ j∈Finset.Ioc D N,((j : ℝ)⁻¹) ^ 2) =
      ∑ j∈Finset.range (N - D),(((D+j+1 : ℕ) : ℝ)⁻¹) ^ 2:=by
    symm
    refine Finset.sum_nbij' (fun j => D+j+1) (fun j => j - (D+1)) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hj':=zc.mp hj
      exact zb.mpr ⟨by omega, by omega⟩
    · intro j hj
      obtain ⟨hl,hu⟩:=zb.mp hj
      exact zc.mpr (by omega)
    · intro j _
      omega
    · intro j hj
      obtain ⟨hl,_⟩:=zb.mp hj
      omega
    · intro _ _
      rfl
  rw [he]
  exact m2c D (N - D) hD
noncomputable def m2 (W : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊R⌋₊).filter (fun p => p.Prime∧¬ p ∣ W)
lemma mf {W : ℕ} {R : ℝ} {p : ℕ} (hp : p∈m2 W R) :
    p.Prime:=(z8.mp hp).2.1
lemma mG {W : ℕ} {R : ℝ} {p : ℕ} (hp : p∈m2 W R) :
    ¬ p ∣ W:=(z8.mp hp).2.2
noncomputable def m4 (p : ℕ) : ℝ:=((p : ℝ) - 1)⁻¹
lemma my {p : ℕ} (hp : p.Prime) : 0≤m4 p:=by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact inv_nonneg.mpr (by linarith)
lemma m1z {D W : ℕ} (hD : 0<D)
    (hW : ∀ p≤D,p.Prime→p ∣ W) (R : ℝ) :
    ∑ p∈m2 W R,(m4 p) ^ 2≤4 / (D : ℝ):=by
  have hsub : m2 W R⊆Finset.Ioc D ⌊R⌋₊ := by
    intro p hp
    have hbound : D<p:=lt_of_not_ge (fun h => mG hp (hW p h (mf hp)))
    exact zb.mpr ⟨hbound,(zb.mp (Finset.mem_of_mem_filter p hp)).2⟩
  have hpoint : ∀ p∈m2 W R,(m4 p) ^ 2≤4*((p : ℝ)⁻¹) ^ 2:=by
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (mf hp).two_le
    have hp₀ : (0 : ℝ) < p := by linarith
    have hle : m4 p≤2*(p : ℝ)⁻¹:=by
      unfold m4
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
      linarith
    have hs:=pow_le_pow_left₀ (my (mf hp)) hle 2
    exact hs.trans_eq (by ring)
  calc
    _≤∑ p∈m2 W R,4*((p : ℝ)⁻¹) ^ 2:=z5 hpoint
    _≤∑ p∈Finset.Ioc D ⌊R⌋₊,4*((p : ℝ)⁻¹) ^ 2 :=
      z2 hsub (fun _ _ _ => by positivity)
    _≤_:=by
      rw [← Finset.mul_sum,div_eq_mul_inv]
      exact z0 (m1Q D ⌊R⌋₊ hD) (by norm_num)
lemma m0K {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D W : ℕ} (hD : 2≤D) (hW : ∀ p≤D,p.Prime→p ∣ W) (R : ℝ) (m : Option ι)
    (v : (m2 W R→Finset ι × Finset ι)→ℝ) {C : ℝ} (hC : 0≤C)
    (hv : ∀ a,|v a|≤C) :
    |(∑ a : m2 W R→Finset ι × Finset ι,v a*∏ p : m2 W R,mv p m (a p)) -
      ∑ a : m2 W R→Finset ι × Finset ι,
        v a*∏ p : m2 W R,ml (m4 p) m (a p)| ≤
    C*(∏ p∈m2 W R,(1+m4 p)) ^ (Fintype.card ι+m.elim 0 (fun _ => 1)) *
      (Real.exp (8*(Fintype.card (Finset ι × Finset ι) : ℝ) / D) - 1):=by
  classical
  let T:=m2 W R
  let K : ℝ:=Fintype.card (Finset ι × Finset ι)
  let n:=Fintype.card ι+m.elim 0 (fun _ => 1)
  let b : T→ℝ:=fun p => (1+m4 p) ^ n
  let δ : T→ℝ:=fun p => ∑ ab : Finset ι × Finset ι,
    |mv (p : ℕ) m ab - ml (m4 p) m ab|
  have hb : ∀ p : T,1≤b p:=fun p => one_le_pow₀
    (by linarith [my (mf p.2)])
  have h:=m0U (ι:=T) (α:=fun _ => Finset ι × Finset ι)
    (fun p => mv (p : ℕ) m) (fun p => ml (m4 p) m)
    v C hC hv b δ (fun p => (m2d
      (my (mf p.2)) m).symm) (fun _ => rfl) hb
  have hδ : ∑ p : T,δ p≤8*K / (D : ℝ):=by
    calc
      _≤∑ p : T,(2*K)*(m4 p) ^ 2:=by
        refine z5 (fun p _ => ?_)
        have hprime:=mf p.2
        have hdvd:=mG p.2
        have hgt : D<(p : ℕ):=lt_of_not_ge (fun he => hdvd (hW p he hprime))
        have hp3 : 3 ≤ (p : ℕ) := by omega
        exact m0V (by exact_mod_cast hp3) m
      _=2*K*∑ p∈T,(m4 p) ^ 2:=by
        rw [← Finset.mul_sum]
        exact congrArg (fun x : ℝ => 2*K*x)
          (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (m4 p) ^ 2)).symm
      _≤2*K*(4 / (D : ℝ)):=z0
        (m1z (by omega) hW R) (mul_nonneg (by norm_num) (z6 _))
      _ = _ := by ring
  have he : (∏ p : T,b p)=(∏ p∈T,(1+m4 p)) ^ n:=by
    rw [← Finset.prod_pow]
    exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => (1+m4 p) ^ n)).symm
  rw [he] at h
  exact h.trans (z0
    (sub_le_sub_right (Real.exp_le_exp.mpr hδ) 1)
    (mul_nonneg hC (pow_nonneg (Finset.prod_nonneg (fun p hp =>
      by linarith [my (mf hp)])) _)))
lemma m0y {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι→ℕ) (hh : Function.Injective h) {M b : ℕ} (hM : 0<M)
    (hadm : ∀ p,p.Prime→∃ x,∀ i,¬ p ∣ M*x+b+h i) (D : ℕ) :
    ∃ W ν : ℕ,0<W∧M ∣ W∧ν<W∧ν ≡ b [MOD M] ∧
      (∀ p≤D,p.Prime→p ∣ W) ∧
      (∀ i,(ν+h i).Coprime W) ∧
      (∀ p,p.Prime→¬ p ∣ W→Function.Injective (fun i => h i % p)):=by
  classical
  let δ : ι × ι→ℕ:=fun ij => if ij.1=ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
  let W:=M*(D.factorial*∏ ij : ι × ι,δ ij)
  have hδ : ∀ ij,0<δ ij:=by
    intro ij
    unfold δ
    split_ifs with hi
    · exact Nat.one_pos
    · exact Nat.dist_pos_of_ne (hh.ne hi)
  have hW : 0<W:=Nat.mul_pos hM (Nat.mul_pos (Nat.factorial_pos D)
    (Finset.prod_pos (fun ij _ => hδ ij)))
  have hMW : M ∣ W:=dvd_mul_right _ _
  have hpW : ∀ p≤D,p.Prime→p ∣ W:=by
    intro p hp hp'
    exact ((hp'.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  let a : ℕ→ℕ:=fun p => if hp : p.Prime then Classical.choose (hadm p hp) else 0
  have ha : ∀ p,p.Prime→∀ i,¬ p ∣ M*a p+b+h i:=by
    intro p hp i
    rw [show a p = Classical.choose (hadm p hp) by exact dif_pos hp]
    exact Classical.choose_spec (hadm p hp) i
  let z:=Nat.chineseRemainderOfFinset a id W.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  let ν:=(M*(z : ℕ)+b) % W
  refine ⟨W,ν,hW,hMW,Nat.mod_lt _ hW,?_,hpW,?_,?_⟩
  · exact ((Nat.mod_modEq _ _).of_dvd hMW).trans (Nat.modEq_modulus_mul_add_iff.mp (Nat.ModEq.refl _))
  · intro i
    by_contra hc
    obtain ⟨p,hp,hdiv,hdW⟩:=Nat.Prime.not_coprime_iff_dvd.mp hc
    have hz : (z : ℕ) ≡ a p [MOD p]:=z.2 p (Nat.mem_primeFactors.mpr ⟨hp,hdW,hW.ne'⟩)
    have hmod : ν+h i ≡ M*a p+b+h i [MOD p] :=
      (((Nat.mod_modEq _ _).of_dvd hdW).add_right (h i)).trans
        (((hz.mul_left M).add_right b).add_right (h i))
    exact ha p hp i (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
  · intro p hp hnp i j hij
    by_contra hne
    have hdist : p ∣ Nat.dist (h i) (h j):=by
      obtain hle | hle:=le_total (h i) (h j)
      · rw [Nat.dist_eq_sub_of_le hle]
        exact (Nat.modEq_iff_dvd' hle).mp hij
      · rw [Nat.dist_eq_sub_of_le_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp (Eq.symm hij)
    have hd : δ (i,j) ∣ ∏ ij : ι × ι,δ ij :=
      Finset.dvd_prod_of_mem δ (Finset.mem_univ (i,j))
    have hv : δ (i,j)=Nat.dist (h i) (h j):=if_neg hne
    exact hnp (((hv ▸ hdist : p ∣ δ (i,j)).trans hd).trans
      ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))
noncomputable def m0z (n : ℕ) : ℝ:=if n.Prime then Real.log n else 0
lemma m20 {ι : Type*} [Fintype ι] (n : ι→ℕ) {L : ℝ}
    (hL : ∀ i,(n i).Prime→Real.log (n i)≤L) :
    ∑ i : ι,m0z (n i) ≤
      (((Finset.univ : Finset ι).filter fun i => (n i).Prime).card : ℝ)*L:=by
  unfold m0z
  rw [← Finset.sum_filter]
  calc
    _≤∑ _i∈(Finset.univ : Finset ι).filter (fun i => (n i).Prime),L :=
      z5 (fun i hi => hL i (z8.mp hi).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
lemma m0P {ι : Type*} [Fintype ι] (r : ℕ) (S : Finset ℕ)
    (f : ℕ→ι→ℕ) (u : ℕ→ℝ) {L : ℝ} (hL : 0≤L)
    (hlog : ∀ n∈S,∀ i,(f n i).Prime→Real.log (f n i)≤L)
    (h : (r : ℝ)*L*(∑ n∈S,u n ^ 2) <
      ∑ n∈S,u n ^ 2*∑ i : ι,m0z (f n i)) :
    ∃ n∈S,r≤((Finset.univ : Finset ι).filter fun i => (f n i).Prime).card:=by
  by_contra! hn
  apply (not_le_of_gt h)
  rw [Finset.mul_sum]
  refine z5 (fun n hnS => ?_)
  have hcard : (((Finset.univ : Finset ι).filter fun i => (f n i).Prime).card : ℝ)≤r :=
    Nat.cast_le.mpr (hn n hnS).le
  rw [mul_comm ((r : ℝ)*L)]
  exact z0 ((m20 (f n) (hlog n hnS)).trans
    (z1 hcard hL)) (sq_nonneg _)
lemma m1A {M b n N : ℕ} (h : M*N+b<n)
    (hmod : n ≡ b [MOD M]) :
    ∃ x,N<x∧n=M*x+b:=by
  have hbn : b ≤ n := by omega
  obtain ⟨x,hx⟩:=(Nat.modEq_iff_dvd' hbn).mp hmod.symm
  have hnx : n = M * x + b := by omega
  refine ⟨x,?_,hnx⟩
  by_contra! hle
  exact (not_le_of_gt h) (hnx ▸ Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)
noncomputable def mA {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ (((j.val+1 : ℕ) : ℝ) / L)
noncomputable def mM {L : ℕ} (R : ℝ) (j : Fin L) : ℝ :=
  R ^ ((j.val : ℝ) / L)
noncomputable def mI {L : ℕ} (R : ℝ) (j : Fin L) : Finset ℕ :=
  Finset.Ioc (if j.val=0 then 0 else ⌊mM R j⌋₊) ⌊mA R j⌋₊
lemma m1u {L : ℕ} {R : ℝ} (hR : 1≤R) (j : Fin L) :
    mM R j≤mA R j:=by
  unfold mM mA
  exact z3 hR (zd
    (by exact_mod_cast Nat.le_succ j.val) (z6 L))
lemma m2o {L : ℕ} {R : ℝ} (hR : 1≤R) (j : Fin L) :
    mA R j≤R:=by
  unfold mA
  conv_rhs => rw [← Real.rpow_one R]
  exact z3 hR ((div_le_one₀ (Nat.cast_pos.mpr
    (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma m2p {L : ℕ} {R : ℝ} (hR : 1≤R) (j : Fin L) :
    mI R j⊆Finset.Ioc 0 ⌊R⌋₊ := by
  intro n hn
  obtain ⟨hlo,hhi⟩:=zb.mp hn
  exact zb.mpr ⟨(Nat.zero_le _).trans_lt hlo,
    hhi.trans (Nat.floor_mono (m2o hR j))⟩
lemma m1N {L : ℕ} {R : ℝ} (hR : 1≤R) {i j : Fin L} (hij : i ≠ j) :
    Disjoint (mI R i) (mI R j):=by
  suffices H : ∀ a b : Fin L,a<b→Disjoint (mI R a) (mI R b) by
    obtain h | h:=lt_or_gt_of_ne hij
    · exact H _ _ h
    · exact (H _ _ h).symm
  intro a b h
  have hab : a.val<b.val:=h
  have hb : b.val ≠ 0 := by omega
  unfold mI
  rw [if_neg hb]
  apply Finset.Ioc_disjoint_Ioc_of_le
  apply Nat.floor_mono
  exact z3 hR (zd
    (by exact_mod_cast Nat.succ_le_of_lt hab) (z6 L))
lemma m2i {ι : Type*} [Fintype ι] {L : ℕ} (hL : 0<L)
    {R : ℝ} (hR : 1≤R) {a : ι→Fin L} {n : ι→ℕ}
    (ha : ∑ i,((a i).val+1)≤L) (hn : ∀ i,n i∈mI R (a i)) :
    (∏ i,(n i : ℝ))≤R:=by
  have hR₀ : 0 < R := by linarith
  have hexp : (∑ i,(((a i).val+1 : ℕ) : ℝ) / (L : ℝ))≤1:=by
    rw [← Finset.sum_div,div_le_one₀ (Nat.cast_pos.mpr hL),← Nat.cast_sum]
    exact_mod_cast ha
  calc
    _≤∏ i,mA R (a i):=by
      refine Finset.prod_le_prod (fun i _ => z6 _) (fun i _ => ?_)
      exact (Nat.cast_le.mpr (zb.mp (hn i)).2).trans
        (Nat.floor_le (zg hR₀.le _))
    _=R ^ (∑ i,(((a i).val+1 : ℕ) : ℝ) / (L : ℝ)):=(Real.rpow_sum_of_pos hR₀ _ _).symm
    _≤R:=(z3 hR hexp).trans_eq (Real.rpow_one _)
lemma m2j {W : ℕ} (hW : 0<W) :
    ∃ C : ℝ,0≤C∧∀ {L : ℕ} (R : ℝ),1≤R→∀ j : Fin L,
      |(∑ d∈mI R j,mb W d) -
        (W.totient : ℝ) / (W : ℝ)*Real.log R / (L : ℝ)|≤C:=by
  obtain ⟨C,hC⟩:=m0I hW
  have hC₀ : 0≤C:=(abs_nonneg _).trans (hC 1 le_rfl)
  refine ⟨2 * C, by linarith, fun {L} R hR j => ?_⟩
  have hR₀ : 0 < R := by linarith
  have hL : (0 : ℝ)<L:=Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hlo : 1≤mM R j :=
    Real.one_le_rpow hR (div_nonneg (z6 _) hL.le)
  have hhi : 1≤mA R j:=hlo.trans (m1u hR j)
  let f : ℝ→ℝ:=fun x => ∑ d∈Finset.Ioc 0 ⌊x⌋₊,mb W d
  let ρ : ℝ:=(W.totient : ℝ) / W
  have hh : |f (mA R j) - ρ*Real.log (mA R j)|≤C:=hC _ hhi
  have hl : |f (mM R j) - ρ*Real.log (mM R j)|≤C:=hC _ hlo
  have hlog : Real.log (mA R j) - Real.log (mM R j)=Real.log R / (L : ℝ):=by
    unfold mA mM
    rw [Real.log_rpow hR₀,Real.log_rpow hR₀,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  by_cases hj : j.val=0
  · have he : Real.log (mA R j)=Real.log R / (L : ℝ):=by
      unfold mA
      rw [Real.log_rpow hR₀,hj]
      push_cast
      ring
    rw [mI,if_pos hj]
    change |f (mA R j) - ρ*Real.log R / (L : ℝ)|≤_
    rw [mul_div_assoc,← he]
    exact hh.trans (by linarith)
  · rw [mI,if_neg hj]
    have he : ∑ d∈Finset.Ioc ⌊mM R j⌋₊ ⌊mA R j⌋₊,mb W d =
        f (mA R j) - f (mM R j):=by
      unfold f
      rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _)
        (Nat.floor_mono (m1u hR j)),Finset.sum_union
          (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
    rw [he]
    change |f (mA R j) - f (mM R j) - ρ*Real.log R / (L : ℝ)|≤_
    rw [mul_div_assoc,← hlog,mul_sub]
    have he' : f (mA R j) - f (mM R j) -
        (ρ*Real.log (mA R j) - ρ*Real.log (mM R j)) =
        (f (mA R j) - ρ*Real.log (mA R j)) -
        (f (mM R j) - ρ * Real.log (mM R j)) := by ring
    rw [he']
    have htri:=abs_sub_le (f (mA R j) - ρ*Real.log (mA R j)) 0
      (f (mM R j) - ρ*Real.log (mM R j))
    simp only [sub_zero,zero_sub,abs_neg] at htri
    exact htri.trans (by linarith only [hh, hl])
def m0 {T : Finset ℕ} (s : Finset T) : ℕ :=
  ∏ p∈s,(p : ℕ)
noncomputable def mg {T : Finset ℕ} (s : Finset T) : ℝ :=
  ∏ p∈s,m4 p
lemma m1R (W : ℕ) (R : ℝ) (A : Finset ℕ)
    (hA : A⊆Finset.Ioc 0 ⌊R⌋₊) :
    (∑ s∈(Finset.univ : Finset (Finset (m2 W R))).filter
      (fun s => m0 s∈A),mg s) =
        ∑ n∈A,mb W n:=by
  classical
  let T:=m2 W R
  let e : T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
  let S:=(Finset.univ : Finset (Finset T)).filter (fun s => m0 s∈A)
  have hprime : ∀ s : Finset T,∀ p∈s.map e,p.Prime:=by
    intro s p hp
    obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp hp
    exact mf p.2
  have hndvd : ∀ s : Finset T,∀ p∈s.map e,¬ p ∣ W:=by
    intro s p hp
    obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp hp
    exact mG p.2
  have hval (s : Finset T) : (∏ p∈s.map e,p)=m0 s:=by
    rw [Finset.prod_map];rfl
  have hinj : Function.Injective (m0 (T:=T)):=by
    intro s t hst
    apply Finset.map_injective e
    rw [← Nat.primeFactors_prod (hprime s),← Nat.primeFactors_prod (hprime t),hval,hval,hst]
  have hweight (s : Finset T) : mb W (m0 s)=mg s:=by
    rw [← hval s,m0g (hprime s) (hndvd s),Finset.prod_map]
    rfl
  change (∑ s∈S,mg s)=_
  calc
    _=∑ s∈S,mb W (m0 s) :=
      z4 rfl (fun s _ => (hweight s).symm)
    _=∑ n∈S.image m0,mb W n:=(Finset.sum_image hinj.injOn).symm
    _=_:=by
      refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnS => ?_)
      · obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hn
        exact (z8.mp hs).2
      · by_contra hne
        have hgood : Squarefree n∧n.Coprime W:=by
          by_contra h
          exact hne (by simp [mb, h])
        have hsub : n.primeFactors⊆T:=by
          intro p hp
          obtain ⟨hp',hpd,hn₀⟩:=Nat.mem_primeFactors.mp hp
          exact z8.mpr ⟨zb.mpr ⟨hp'.pos,
            (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hpd).trans (zb.mp (hA hn)).2⟩,
            hp',hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
        let s : Finset T:=T.attach.filter (fun p => (p : ℕ)∈n.primeFactors)
        have hs : s.map e=n.primeFactors:=by
          ext p
          constructor
          · intro hx
            obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hx
            exact (z8.mp hp).2
          · intro hp
            exact Finset.mem_map.mpr ⟨⟨p,hsub hp⟩,z8.mpr
              ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
        have hsn : m0 s=n:=by
          rw [← hval s,hs,Nat.prod_primeFactors_of_squarefree hgood.1]
        exact hnS (Finset.mem_image.mpr ⟨s,z8.mpr
          ⟨Finset.mem_univ _,hsn.symm ▸ hn⟩,hsn⟩)
def m05 {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] :
    (β→Finset ι × Finset ι) ≃ (ι→Finset β × Finset β) where
  toFun a i:=(Finset.univ.filter (fun p => i∈(a p).1),
    Finset.univ.filter (fun p => i∈(a p).2))
  invFun b p:=(Finset.univ.filter (fun i => p∈(b i).1),
    Finset.univ.filter (fun i => p∈(b i).2))
  left_inv a:=by
    funext p
    apply Prod.ext <;> ext i <;> simp
  right_inv a:=by
    funext i
    apply Prod.ext <;> ext p <;> simp
noncomputable def mx {ι : Type*} [DecidableEq ι]
    (w : ℝ) (m : Option ι) (i : ι) (a b : Finset ι) : ℝ :=
  if some i=m then
    (if i∈a then w else 1)*(if i∈b then w else 1)
  else if (i∈a ↔ i∈b) then (if i∈a then w else 1) else 0
lemma m1v {ι : Type*} [DecidableEq ι]
    (m : Option ι) (a : Finset ι) (i : ι) :
    i∈mj m a ↔ some i ≠ m∧i∈a:=by
  cases m <;> simp [mj]
lemma m1G {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (m : Option ι) (a b : Finset ι) :
    ml w m (a,b)=∏ i : ι,mx w m i a b:=by
  classical
  have he : mj m a=mj m b ↔
      ∀ i,some i ≠ m→(i∈a ↔ i∈b):=by
    rw [Finset.ext_iff]
    simp only [m1v]
    constructor
    · intro h i hi
      simpa [hi] using h i
    · intro h i
      by_cases hi : some i=m
      · simp [hi]
      · simp [hi,h i hi]
  by_cases h : mj m a=mj m b
  · unfold ml
    rw [if_pos h]
    have hpoint : ∀ i : ι,mx w m i a b =
        (if i∈a then w else 1)*(if some i=m∧i∈b then w else 1):=by
      intro i
      by_cases hi : some i=m
      · simp [mx,hi]
      · simp [mx,hi,(he.mp h) i hi]
    simp only [hpoint,Finset.prod_mul_distrib]
    rw [← Finset.prod_filter,← Finset.prod_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : ι => some i=m∧i∈b)).card =
        b.card - (mj m b).card:=by
      have heq : Finset.univ.filter (fun i : ι => some i=m∧i∈b) =
          b.filter (fun i => some i = m) := by ext i; simp [and_comm]
      rw [heq]
      have herase : b.filter (fun i => some i ≠ m)=mj m b:=by
        ext i
        simp [m1v,and_comm]
      have hsplit:=Finset.card_filter_add_card_filter_not
        (s:=b) (p:=fun i => some i=m)
      rw [herase] at hsplit
      omega
    rw [hcard,← pow_add,← h]
    have hle : (mj m a).card≤b.card:=h ▸ Finset.card_le_card (m0J m b)
    congr 1
    omega
  · unfold ml
    rw [if_neg h]
    obtain ⟨i,hn⟩:=not_forall.mp (he.not.mp h)
    have hi : some i ≠ m:=fun hi => hn (fun hh => (hh hi).elim)
    have hab : ¬ (i∈a ↔ i∈b):=fun hh => hn (fun _ => hh)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [mx, hi, hab])
noncomputable def mr {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (w : β→ℝ) (m : Option ι) (i : ι) (st : Finset β × Finset β) : ℝ :=
  if some i=m then (∏ p∈st.1,w p)*(∏ p∈st.2,w p)
  else if st.1=st.2 then ∏ p∈st.1,w p else 0
lemma m0W {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β→ℝ) (m : Option ι)
    (a : β→Finset ι × Finset ι) :
    (∏ p : β,ml (w p) m (a p)) =
      ∏ i : ι,mr w m i (m05 a i):=by
  classical
  have hc : (∏ p : β,ml (w p) m (a p)) =
      ∏ p : β,∏ i : ι,mx (w p) m i (a p).1 (a p).2:=by
    exact Finset.prod_congr rfl (fun p _ => m1G _ _ _ _)
  rw [hc,Finset.prod_comm]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  let s : Finset β:=Finset.univ.filter (fun p => i∈(a p).1)
  let t : Finset β:=Finset.univ.filter (fun p => i∈(a p).2)
  change (∏ p : β,mx (w p) m i (a p).1 (a p).2) =
    mr w m i (s,t)
  by_cases hi : some i=m
  · simp only [mx,mr,if_pos hi,Finset.prod_mul_distrib]
    rw [← Finset.prod_filter,← Finset.prod_filter]
  · simp only [mx,mr,if_neg hi]
    have he : s=t ↔ ∀ p : β,i∈(a p).1 ↔ i∈(a p).2:=by
      rw [Finset.ext_iff]
      simp [s,t]
    by_cases h : s=t
    · rw [if_pos h]
      simp only [if_pos (he.mp h _)]
      rw [← Finset.prod_filter]
    · rw [if_neg h]
      obtain ⟨p,hp⟩:=not_forall.mp (he.not.mp h)
      exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
lemma m18 {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq β] [DecidableEq ι] (w : β→ℝ) (m : Option ι)
    (v : (ι→Finset β × Finset β)→ℝ) :
    (∑ a : β→Finset ι × Finset ι,v (m05 a)*∏ p : β,ml (w p) m (a p)) =
      ∑ b : ι→Finset β × Finset β,v b*∏ i : ι,mr w m i (b i):=by
  apply Fintype.sum_equiv m05
  intro a
  rw [m0W]
def mn (N q a : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun n => n ≡ a [MOD q])
lemma m1w {N q a : ℕ} (hq : 0<q) :
    N / q≤(mn N q a).card∧(mn N q a).card≤N / q+1:=by
  constructor
  · rw [← Finset.card_range (N / q)]
    refine Finset.card_le_card_of_injOn (fun j => q*j+a % q) (fun j hj => ?_) ?_
    · change q*j+a % q∈mn N q a
      have hj':=zc.mp hj
      have hm:=Nat.mod_lt a hq
      have hmul : q * (j + 1) ≤ q * (N / q) := Nat.mul_le_mul_left q (by omega)
      have hle:=Nat.div_add_mod N q
      refine z8.mpr ⟨zc.mpr ?_,?_⟩
      · rw [Nat.mul_succ] at hmul
        omega
      · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
    · intro i _ j _ h
      change q*i+a % q=q*j+a % q at h
      have hmul : q * i = q * j := by omega
      exact Nat.eq_of_mul_eq_mul_left hq hmul
  · rw [← Finset.card_range (N / q+1)]
    refine Finset.card_le_card_of_injOn (fun n => n / q) (fun n hn => ?_) ?_
    · have hn':=zc.mp (z8.mp hn).1
      exact zc.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro m hm n hn h
      change m / q=n / q at h
      have he : m % q=n % q :=
        (z8.mp hm).2.trans (z8.mp hn).2.symm
      rw [← Nat.div_add_mod m q,← Nat.div_add_mod n q,h,he]
lemma m0r {x : ℝ} (hx : 0≤x) {q a : ℕ} (hq : 0<q) :
    |((mn ⌊x⌋₊ q a).card : ℝ) - x / (q : ℝ)|≤1:=by
  obtain ⟨hl,hu⟩:=m1w (N:=⌊x⌋₊) (a:=a) hq
  have hnn : 0≤x / (q : ℝ):=div_nonneg hx (z6 q)
  have hf : (⌊x⌋₊ / q : ℕ)=⌊x / (q : ℝ)⌋₊ := (Nat.floor_div_natCast _ _).symm
  rw [hf] at hl hu
  have hrl : (↑⌊x / (q : ℝ)⌋₊ : ℝ) ≤ (mn ⌊x⌋₊ q a).card := by exact_mod_cast hl
  have hru : ((mn ⌊x⌋₊ q a).card : ℝ) ≤ ↑⌊x / (q : ℝ)⌋₊ + 1 := by exact_mod_cast hu
  rw [abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one (x / (q : ℝ))]
  · linarith [Nat.floor_le hnn]
lemma m1S {x y : ℝ} (hx : 0≤x) (hxy : x≤y) {q a : ℕ} (hq : 0<q) :
    |(((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
      (y - x) / (q : ℝ)|≤2:=by
  have he : mn ⌊x⌋₊ q a ∪
      ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]))=mn ⌊y⌋₊ q a:=by
    ext n
    simp only [mn,Finset.mem_union,z8,zc,zb]
    have hh:=Nat.floor_mono hxy
    constructor
    · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
      · exact ⟨by omega, hr⟩
      · exact ⟨by omega, hr⟩
    · rintro ⟨hn,hr⟩
      by_cases hn' : n≤⌊x⌋₊
      · exact Or.inl ⟨by omega, hr⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
  have hdis : Disjoint (mn ⌊x⌋₊ q a)
      ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])):=by
    refine Finset.disjoint_left.mpr (fun n hn hn' => ?_)
    have hl:=zc.mp (z8.mp hn).1
    have hh:=(zb.mp (z8.mp hn').1).1
    omega
  have heq:=Finset.card_union_of_disjoint hdis
  rw [he] at heq
  have hcast:=congrArg (fun n : ℕ => (n : ℝ)) heq
  push_cast at hcast
  have hdiff : (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
      (y - x) / (q : ℝ) =
    (((mn ⌊y⌋₊ q a).card : ℝ) - y / (q : ℝ)) -
      (((mn ⌊x⌋₊ q a).card : ℝ) - x / (q : ℝ)):=by
    rw [sub_div]
    linarith only [hcast]
  rw [hdiff]
  have htri:=abs_sub_le (((mn ⌊y⌋₊ q a).card : ℝ) - y / (q : ℝ)) 0
    (((mn ⌊x⌋₊ q a).card : ℝ) - x / (q : ℝ))
  simp only [sub_zero,zero_sub,abs_neg] at htri
  exact htri.trans (by
    have h:=add_le_add (m0r (hx.trans hxy) (a:=a) hq)
      (m0r hx (a:=a) hq)
    norm_num at h ⊢
    exact h)
noncomputable def thetaProgression (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ p∈(Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime∧p ≡ a [MOD q]),Real.log p
noncomputable def progressionError (x : ℝ) (q a : ℕ) : ℝ :=
  |thetaProgression x q a - x / (q.totient : ℝ)|
def m0p (q : ℕ) : Finset ℕ :=
  (Finset.range (q+2)).filter (fun a => a.Coprime q)
lemma m0n (q : ℕ) : (m0p q).Nonempty :=
  ⟨1, z8.mpr ⟨zc.mpr (by omega), Nat.coprime_one_left _⟩⟩
noncomputable def m1 (x : ℝ) (q : ℕ) : ℝ :=
  ((m0p q).image (progressionError x q)).max'
    ((m0n q).image _)
lemma mJ (x : ℝ) (q : ℕ) :
    ∃ a : ℕ,a.Coprime q∧m1 x q=progressionError x q a:=by
  have h:=Finset.max'_mem ((m0p q).image (progressionError x q))
    ((m0n q).image _)
  obtain ⟨a,ha,he⟩:=Finset.mem_image.mp h
  exact ⟨a,(z8.mp ha).2,he.symm⟩
lemma me (x : ℝ) (q : ℕ) : 0≤m1 x q:=by
  obtain ⟨a,-,ha⟩:=mJ x q
  exact ha ▸ abs_nonneg _
lemma m0h {x : ℝ} {q a : ℕ} (hq : 0<q) (ha : a.Coprime q) :
    progressionError x q a≤m1 x q:=by
  have hcop : (a % q).Coprime q:=by
    change Nat.gcd (a % q) q=1
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact ha
  have hamem : a % q∈m0p q :=
    z8.mpr ⟨zc.mpr ((Nat.mod_lt _ hq).trans (by omega)), hcop⟩
  have he : progressionError x q (a % q)=progressionError x q a:=by
    unfold progressionError thetaProgression
    have hsets : ((Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime∧p ≡ a % q [MOD q])) =
        (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime∧p ≡ a [MOD q]):=by
      ext p
      simp only [z8]
      change (_∧_∧p % q=(a % q) % q) ↔ (_∧_∧p % q=a % q)
      rw [Nat.mod_mod]
    rw [hsets]
  rw [← he]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)
lemma m1H {x : ℝ} (hx : 2≤x) {q a : ℕ} (hq : 0<q)
    (hqx : (q : ℝ)≤x) :
    progressionError x q a≤(2*Real.log x+1)*(x / (q.totient : ℝ)):=by
  have hq' : (0 : ℝ)<q:=Nat.cast_pos.mpr hq
  have hφ : (0 : ℝ)<q.totient:=Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpos : 0≤thetaProgression x q a:=zf (fun p _ => Real.log_natCast_nonneg p)
  have hsize := (abs_le.mp (m0r (by linarith : 0 ≤ x) (a := a) hq)).2
  have hsz : ((mn ⌊x⌋₊ q a).card : ℝ)≤2*(x / (q.totient : ℝ)):=by
    have h₁ : 1 ≤ x / (q : ℝ) := (le_div_iff₀ hq').mpr (by simpa using hqx)
    have h₂ : x / (q : ℝ)≤x / (q.totient : ℝ) :=
      ze (by linarith) hφ (Nat.cast_le.mpr (Nat.totient_le q))
    linarith
  have ht : thetaProgression x q a≤(2*(x / (q.totient : ℝ)))*Real.log x:=by
    have hsub : (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime∧p ≡ a [MOD q]) ⊆
        mn ⌊x⌋₊ q a:=fun p hp =>
      z8.mpr ⟨(z8.mp hp).1,(z8.mp hp).2.2⟩
    apply (z2 hsub (fun p _ _ => Real.log_natCast_nonneg p)).trans
    have hterm : ∀ p∈mn ⌊x⌋₊ q a,Real.log p≤Real.log x:=by
      intro p hp
      by_cases hp₀ : p=0
      · simpa [hp₀] using hlog
      · have hp':=zc.mp (z8.mp hp).1
        exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₀))
          ((Nat.cast_le.mpr (Nat.le_of_lt_succ hp')).trans (Nat.floor_le (by linarith)))
    calc
      _≤∑ _p∈mn ⌊x⌋₊ q a,Real.log x:=z5 hterm
      _ = ((mn ⌊x⌋₊ q a).card : ℝ) * Real.log x := by simp [nsmul_eq_mul]
      _≤_:=z1 hsz hlog
  unfold progressionError
  rw [abs_le]
  constructor <;> nlinarith only [hpos, ht, div_nonneg (show 0 ≤ x by linarith) hφ.le,
    mul_nonneg (div_nonneg (show 0 ≤ x by linarith) hφ.le) hlog]
lemma m0d {x : ℝ} (hx : 2≤x) {q : ℕ} (hq : 0<q)
    (hqx : (q : ℝ)≤x) :
    m1 x q≤(2*Real.log x+1)*(x / (q.totient : ℝ)):=by
  obtain ⟨a,-,ha⟩:=mJ x q
  rw [ha]
  exact m1H hx hq hqx
def HasBombieriVinogradov : Prop :=
  ∀ A : ℝ,0<A→∃ B C : ℝ,∀ x : ℝ,2≤x →
    ∀ a : ℕ→ℕ,(∀ q,(a q).Coprime q) →
      ∑ q∈Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,progressionError x q (a q)
        ≤ C*x / Real.log x ^ A
lemma m1m {hbv : HasBombieriVinogradov} {A : ℝ} (hA : 0<A) :
    ∃ B C : ℝ,∀ x : ℝ,2≤x→∀ Q : ℕ,Q≤⌊Real.sqrt x / Real.log x ^ B⌋₊ →
      ∑ q∈Finset.Icc 1 Q,m1 x q≤C*x / Real.log x ^ A:=by
  obtain ⟨B,C,h⟩:=hbv A hA
  refine ⟨B,C,fun x hx Q hQ => ?_⟩
  choose a ha he using (mJ x)
  have hsum:=h x hx a ha
  calc
    _≤∑ q∈Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,m1 x q :=
      z2
        (fun q hq => z9.mpr ⟨(z9.mp hq).1,(z9.mp hq).2.trans hQ⟩)
        (fun q _ _ => me x q)
    _ ≤ _ := by simp_rw [he]; exact hsum
lemma m2f {x : ℝ} (hx : 2≤x) {Q : ℕ}
    (hQ : (Q : ℝ)≤x) (w : ℕ→ℝ) :
    (∑ q∈Finset.Icc 1 Q,w q*m1 x q) ^ 2 ≤
      (∑ q∈Finset.Icc 1 Q,m1 x q)*((2*Real.log x+1)*x) *
        ∑ q∈Finset.Icc 1 Q,(w q) ^ 2 / (q.totient : ℝ):=by
  let I:=Finset.Icc 1 Q
  let E:=m1 x
  have hE : ∀ q,0≤E q:=me x
  calc
    _≤(∑ q∈I,E q)*∑ q∈I,(w q) ^ 2*E q:=by
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I (fun q _ => hE q)
        (fun q _ => mul_nonneg (sq_nonneg _) (hE q))
        (fun q _ => by ring_nf; exact le_rfl)
    _≤_:=by
      rw [mul_assoc]
      apply z0 _ (zf (fun q _ => hE q))
      rw [Finset.mul_sum]
      refine z5 (fun q hq => ?_)
      obtain ⟨hlo,hhi⟩:=z9.mp hq
      have he:=m0d hx hlo ((Nat.cast_le.mpr hhi).trans hQ)
      exact (z0 he (sq_nonneg _)).trans_eq (by ring)
noncomputable def mE {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι→Fin L)→ℝ) (n : ι→ℕ) : ℝ :=
  ∑ a : ι→Fin L,c a*∏ i : ι,(if n i∈mI R (a i) then 1 else 0)
lemma m08 {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (R : ℝ) (c : (ι→Fin L)→ℝ) (n : ι→ℕ) :
    mE R c n=∑ a∈Finset.univ.filter (fun a => ∀ i,n i∈mI R (a i)),c a:=by
  classical
  unfold mE
  rw [Finset.sum_filter]
  refine z4 rfl (fun a _ => ?_)
  by_cases ha : ∀ i,n i∈mI R (a i)
  · simp [ha]
  · obtain ⟨i,hi⟩:=not_forall.mp ha
    have he : (∏ j : ι,(if n j∈mI R (a j) then (1 : ℝ) else 0))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    rw [he,mul_zero]
    exact (if_neg ha).symm
lemma m0b {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    {R : ℝ} (hR : 1≤R) (c : (ι→Fin L)→ℝ) {C : ℝ} (hC : 0≤C)
    (hc : ∀ a,|c a|≤C) (n : ι→ℕ) :
    |mE R c n|≤C:=by
  classical
  rw [m08]
  let S : Finset (ι→Fin L):=Finset.univ.filter (fun a => ∀ i,n i∈mI R (a i))
  have hsub : S.card≤1:=by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    funext i
    by_contra hn
    exact Finset.disjoint_left.mp (m1N hR hn) ((z8.mp ha).2 i)
      ((z8.mp hb).2 i)
  change |∑ a∈S,c a|≤C
  calc
    _≤∑ a∈S,|c a|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _a∈S,C:=z5 (fun a _ => hc a)
    _≤C:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact (z1 (by exact_mod_cast hsub) hC).trans_eq (one_mul _)
lemma m1I {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (hL : 0<L) {R : ℝ} (hR : 1≤R) (c : (ι→Fin L)→ℝ)
    (hc : ∀ a,L<∑ i,((a i).val+1)→c a=0) (n : ι→ℕ)
    (hn : R<∏ i,(n i : ℝ)) : mE R c n=0:=by
  classical
  rw [m08]
  refine Finset.sum_eq_zero (fun a ha => ?_)
  apply hc
  by_contra! h
  exact (not_le_of_gt hn) (m2i hL hR h (z8.mp ha).2)
lemma m04 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ δ : Type*} [Fintype σ] [Fintype δ]
    (a b : (ι→σ)→ℝ) (f g : ι→σ→δ→ℝ) (K : ι→δ→ℝ) :
    ∑ z : ι→δ,
      (∑ x : ι→σ,a x*∏ i,f i (x i) (z i)) *
        (∑ y : ι→σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i) =
      ∑ x : ι→σ,∑ y : ι→σ,a x*b y *
        ∏ i,∑ t : δ,f i (x i) t*g i (y i) t*K i t:=by
  calc
    _=∑ z : ι→δ,∑ x : ι→σ,∑ y : ι→σ,
        a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
      refine z4 rfl (fun z _ => ?_)
      rw [Finset.sum_mul,Finset.sum_mul]
      simp only [Finset.mul_sum,Finset.sum_mul]
      refine z4 rfl (fun x _ => z4 rfl (fun y _ => ?_))
      simp only [Finset.prod_mul_distrib]
      ring
    _=_:=by
      rw [Finset.sum_comm]
      refine z4 rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine z4 rfl (fun y _ => ?_)
      rw [← Finset.mul_sum,← Fintype.prod_sum (fun i t => f i (x i) t*g i (y i) t*K i t)]
noncomputable def mN {L : ℕ} (W : ℕ) (R : ℝ) (j : Fin L) : ℝ :=
  ∑ n∈mI R j,mb W n
lemma m0X {L W : ℕ} {R : ℝ} (hR : 1≤R) (j : Fin L) :
    (∑ s : Finset (m2 W R),
      (if m0 s∈mI R j then 1 else 0)*mg s) =
      mN W R j:=by
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  exact m1R W R (mI R j) (m2p hR j)
lemma m0E {ι : Type*} [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1≤R) (m : Option ι) (i : ι) (a b : Fin L) :
    (∑ s : Finset (m2 W R) × Finset (m2 W R),
      (if m0 s.1∈mI R a then 1 else 0) *
        (if m0 s.2∈mI R b then 1 else 0) *
        mr (fun p : m2 W R => m4 p) m i s) =
      if some i=m then mN W R a*mN W R b
      else if a=b then mN W R a else 0:=by
  classical
  let T:=m2 W R
  let f : Finset T→ℝ:=fun s => if m0 s∈mI R a then 1 else 0
  let g : Finset T→ℝ:=fun s => if m0 s∈mI R b then 1 else 0
  change (∑ s : Finset T × Finset T,f s.1*g s.2 *
    mr (fun p : T => m4 p) m i s)=_
  rw [Fintype.sum_prod_type]
  by_cases hi : some i=m
  · simp only [mr,if_pos hi]
    have hp : ∀ s t : Finset T,
        f s*g t*(mg s*mg t) =
        (f s * mg s) * (g t * mg t) := fun _ _ => by ring
    change (∑ s : Finset T,∑ t : Finset T,
      f s*g t*(mg s*mg t))=_
    simp_rw [hp]
    rw [← Finset.sum_mul_sum,m0X hR a,m0X hR b]
  · simp only [mr,if_neg hi]
    have hs : ∀ s : Finset T,
         (∑ t : Finset T,f s*g t*(if s=t then mg s else 0)) =
           f s*g s*mg s:=by
      intro s
      rw [Finset.sum_eq_single s]
      · rw [if_pos rfl]
      · intro t _ ht
        rw [if_neg ht.symm,mul_zero]
      · simp
    change (∑ s : Finset T,∑ t : Finset T,
      f s*g t*(if s=t then mg s else 0))=_
    simp_rw [hs]
    by_cases hab : a=b
    · subst b
      rw [if_pos rfl,← m0X hR a]
      refine z4 rfl (fun s _ => ?_)
      change (if m0 s∈mI R a then (1 : ℝ) else 0) *
          (if m0 s∈mI R a then (1 : ℝ) else 0)*mg s =
        (if m0 s∈mI R a then (1 : ℝ) else 0)*mg s
      split <;> simp
    · rw [if_neg hab]
      refine Finset.sum_eq_zero (fun s _ => ?_)
      by_cases ha : m0 s∈mI R a
      · have hb : m0 s ∉ mI R b:=fun hb =>
          Finset.disjoint_left.mp (m1N hR hab) ha hb
        simp [f,g,ha,hb]
      · simp [f,g,ha]
noncomputable def m3 {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι→Fin L)→ℝ) (m : Option ι) (x : Fin L→ℝ) : ℝ :=
  ∑ a : ι→Fin L,∑ b : ι→Fin L,c a*c b *
    ∏ i : ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)
lemma m0F {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} {R : ℝ} (hR : 1≤R) (c : (ι→Fin L)→ℝ) (m : Option ι) :
    (∑ z : m2 W R→Finset ι × Finset ι,
      (let z':=m05 z
       mE R c (fun i => m0 (z' i).1) *
       mE R c (fun i => m0 (z' i).2)) *
         ∏ p : m2 W R,ml (m4 p) m (z p)) =
      m3 c m (mN W R):=by
  rw [m18 (v:=fun z =>
    mE R c (fun i => m0 (z i).1) *
    mE R c (fun i => m0 (z i).2))]
  unfold mE m3
  let T:=m2 W R
  rw [m04 c c
    (fun _ j (s : Finset T × Finset T) => if m0 s.1∈mI R j then 1 else 0)
    (fun _ j (s : Finset T × Finset T) => if m0 s.2∈mI R j then 1 else 0)
    (fun i => mr (fun p : T => m4 p) m i)]
  refine z4 rfl (fun a _ => z4 rfl (fun b _ => ?_))
  congr 1
  exact Finset.prod_congr rfl (fun i _ => m0E hR m i (a i) (b i))
lemma m2m {ι : Type*} [DecidableEq ι] (S : Finset ι) (q : ι→ℕ)
    (hcop : Set.Pairwise (S : Set ι) (fun i j => (q i).Coprime (q j))) (a b : ℕ) :
    a ≡ b [MOD ∏ i∈S,q i] ↔ ∀ i∈S,a ≡ b [MOD q i]:=by
  induction S using Finset.induction with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | insert i S hi ih =>
    have hsub : Set.Pairwise (S : Set ι) (fun i j => (q i).Coprime (q j)) :=
      hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
    have hcop' : (q i).Coprime (∏ j∈S,q j) :=
      Nat.Coprime.prod_right (fun j hj => hcop (Finset.mem_insert_self i S)
        (Finset.mem_insert_of_mem hj) (by
          intro h
          exact hi (h ▸ hj)))
    rw [Finset.prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul hcop',ih hsub]
    simp
lemma m21 {W ν : ℕ} (hW : 0<W) (S : Finset ℕ)
    (hp : ∀ p∈S,p.Prime) (hndvd : ∀ p∈S,¬ p ∣ W) (a : ℕ→ℕ) :
    ∃ z : ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈S,p)] ↔
      n ≡ ν [MOD W]∧∀ p∈S,p ∣ n+a p):=by
  classical
  let L:=insert 0 S
  let q : ℕ→ℕ:=fun p => if p=0 then W else p
  let r : ℕ→ℕ:=fun p => if p=0 then ν else p*(a p+1) - a p
  have hzero : 0 ∉ S:=fun h => (hp 0 h).ne_zero rfl
  have hq : ∀ p∈L,q p ≠ 0:=by
    intro p h
    rcases Finset.mem_insert.mp h with (rfl | h)
    · simpa [q] using hW.ne'
    · have hp₀:=(hp p h).ne_zero
      simpa [q,hp₀] using hp₀
  have hcop : Set.Pairwise (L : Set ℕ) (fun p s => (q p).Coprime (q s)):=by
    intro p hpl s hsl hne
    rcases Finset.mem_insert.mp hpl with (rfl | hps) <;>
      rcases Finset.mem_insert.mp hsl with (rfl | hss)
    · exact (hne rfl).elim
    · simpa [q,(hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (hndvd s hss)).symm
    · simpa [q,(hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (hndvd p hps)
    · simpa [q,(hp p hps).ne_zero,(hp s hss).ne_zero] using
        (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
  let z:=Nat.chineseRemainderOfFinset r q L hq hcop
  refine ⟨z,fun n => ?_⟩
  have hprod : ∏ p∈L,q p=W*(∏ p∈S,p):=by
    rw [show L=insert 0 S from rfl,Finset.prod_insert hzero]
    simp only [q,if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl (fun p h => if_neg (hp p h).ne_zero)
  rw [← hprod,m2m L q hcop]
  have hpoint : (∀ p∈L,n ≡ (z : ℕ) [MOD q p]) ↔ ∀ p∈L,n ≡ r p [MOD q p] :=
    ⟨fun h p hp => (h p hp).trans (z.2 p hp),fun h p hp => (h p hp).trans (z.2 p hp).symm⟩
  rw [hpoint]
  have hroot : ∀ p∈S,(n ≡ r p [MOD q p]) ↔ p ∣ n+a p:=by
    intro p hps
    have pp:=hp p hps
    have hle : a p≤p*(a p+1):=by
      have:=Nat.mul_le_mul_right (a p+1) pp.one_le
      omega
    have hdiv : p ∣ r p+a p:=by
      rw [show r p=p*(a p+1) - a p from if_neg pp.ne_zero,Nat.sub_add_cancel hle]
      exact dvd_mul_right _ _
    have hz:=Nat.modEq_zero_iff_dvd.mpr hdiv
    change (n ≡ r p [MOD if p=0 then W else p]) ↔ _
    rw [if_neg pp.ne_zero,← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => (h.add_right _).trans hz,
      fun h => Nat.ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
  constructor
  · intro h
    refine ⟨?_,fun p hp => (hroot p hp).mp (h p (Finset.mem_insert_of_mem hp))⟩
    simpa [q,r] using h 0 (Finset.mem_insert_self _ _)
  · rintro ⟨hn,hs⟩ p hp
    rcases Finset.mem_insert.mp hp with (rfl | hp)
    · simpa [q,r] using hn
    · exact (hroot p hp).mpr (hs p hp)
lemma m19 {W ν : ℕ} (S : Finset ℕ)
    (hp : ∀ p∈S,p.Prime) (hn : ∀ p∈S,¬ p ∣ W) (a : ℕ→ℕ)
    {z c : ℕ} (hz : z ≡ ν [MOD W]∧∀ p∈S,p ∣ z+a p)
    (hc : (ν+c).Coprime W)
    (hsep : ∀ p∈S,a p % p ≠ c % p) :
    (z+c).Coprime (W*∏ p∈S,p):=by
  apply (Nat.coprime_mul_iff_right).mpr
  constructor
  · by_contra h
    obtain ⟨p,hpp,hdc,hdW⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
    have hmod:=((hz.1.of_dvd hdW).add_right c).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdc)
    exact hpp.not_dvd_one (Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp hmod) hdW |>.trans (by
      rw [hc.gcd_eq_one]))
  · apply Nat.Coprime.prod_right
    intro p hpS
    rw [Nat.coprime_comm,(hp p hpS).coprime_iff_not_dvd]
    intro hdc
    have h₁:=Nat.modEq_zero_iff_dvd.mpr (hz.2 p hpS)
    have h₂:=Nat.modEq_zero_iff_dvd.mpr hdc
    exact hsep p hpS (Nat.ModEq.add_left_cancel' z (h₁.trans h₂.symm))
lemma m1n {x y : ℝ} (hx : 0≤x) (hxy : x≤y)
    (q a c : ℕ) :
    (∑ n∈(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),m0z (n+c)) =
      thetaProgression (y+c) q (a+c) - thetaProgression (x+c) q (a+c):=by
  classical
  let P : ℕ→Prop:=fun p => p.Prime∧p ≡ a+c [MOD q]
  let I:=(Finset.Ioc (⌊x⌋₊ + c) (⌊y⌋₊ + c)).filter P
  let S:=((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
    (fun n => (n+c).Prime)
  have he : (∑ n∈(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),m0z (n+c)) =
      ∑ n ∈ S, Real.log ((n + c : ℕ) : ℝ) := by simp only [S, Finset.sum_filter, m0z]
  rw [he]
  have hbij : (∑ n∈S,Real.log ((n+c : ℕ) : ℝ))=∑ p∈I,Real.log p:=by
    refine Finset.sum_nbij' (fun n => n+c) (fun p => p - c) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rcases z8.mp hn with ⟨hn, hprime⟩
      rcases z8.mp hn with ⟨hn, ha⟩
      rcases zb.mp hn with ⟨hl, hu⟩
      exact z8.mpr ⟨zb.mpr ⟨by omega, by omega⟩,
        hprime,ha.add_right c⟩
    · intro p hp
      obtain ⟨hi,hprime,ha⟩:=z8.mp hp
      obtain ⟨hl,hu⟩:=zb.mp hi
      have hpc : p - c + c = p := by omega
      have hmod : p - c ≡ a [MOD q]:=Nat.ModEq.add_right_cancel' c (hpc.symm ▸ ha)
      exact z8.mpr ⟨z8.mpr
        ⟨zb.mpr ⟨by omega, by omega⟩, hmod⟩, hpc.symm ▸ hprime⟩
    · intro n _
      omega
    · intro p hp
      have hl:=(zb.mp (z8.mp hp).1).1
      omega
    · intro _ _
      rfl
  rw [hbij,thetaProgression,thetaProgression,Nat.floor_add_natCast hx,
    Nat.floor_add_natCast (hx.trans hxy)]
  let B:=(Finset.range (⌊x⌋₊ + c+1)).filter P
  let A:=(Finset.range (⌊y⌋₊ + c+1)).filter P
  change _=(∑ p∈A,Real.log p) - ∑ p∈B,Real.log p
  have huu:=Nat.floor_mono hxy
  have hu : B ∪ I=A:=by
    ext n
    simp only [B,I,A,Finset.mem_union,z8,zc,zb]
    constructor
    · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
    · rintro ⟨hh,hp⟩
      by_cases h : n≤⌊x⌋₊ + c
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
  have hd : Disjoint B I:=by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hl:=zc.mp (z8.mp hp).1
    have hr:=(zb.mp (z8.mp hp').1).1
    omega
  rw [← hu,Finset.sum_union hd,add_sub_cancel_left]
lemma m1d {x y : ℝ} (hx : 0≤x) (hxy : x≤y)
    {q a c : ℕ} (hq : 0<q) (ha : (a+c).Coprime q) :
    |(∑ n∈(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),m0z (n+c)) -
      (y - x) / (q.totient : ℝ)| ≤
      m1 (y+c) q+m1 (x+c) q:=by
  rw [m1n hx hxy]
  have he : thetaProgression (y+c) q (a+c) - thetaProgression (x+c) q (a+c) -
      (y - x) / (q.totient : ℝ) =
    (thetaProgression (y+c) q (a+c) - (y+c) / (q.totient : ℝ)) -
    (thetaProgression (x+c) q (a+c) - (x+c) / (q.totient : ℝ)):=by
    rw [sub_div,add_div,add_div]
    ring
  rw [he]
  have htri:=abs_sub_le
    (thetaProgression (y+c) q (a+c) - (y+c) / (q.totient : ℝ)) 0
    (thetaProgression (x+c) q (a+c) - (x+c) / (q.totient : ℝ))
  simp only [sub_zero,zero_sub,abs_neg] at htri
  exact htri.trans (add_le_add (m0h hq ha) (m0h hq ha))
lemma m0A {ι : Type*} [DecidableEq ι] {s : Finset ι} (h : s.card≤1) :
    s = ∅ ∨ ∃ i,s = {i}:=by
  rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · exact Or.inl he
  · exact Or.inr ⟨i,Finset.Subset.antisymm (fun j hj => Finset.mem_singleton.mpr
      (Finset.card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
noncomputable def m7 {ι : Type*} [DecidableEq ι]
    (p : ℝ) (r d : Finset ι) : ℝ :=
  if r.card≤1∧d⊆r then ((p - 1)⁻¹) ^ r.card*(-p) ^ d.card else 0
noncomputable def m8 {ι : Type*} [DecidableEq ι]
    (p : ℝ) (m : Option ι) (d e : Finset ι) : ℝ :=
  if d ∪ e = ∅ then 1
  else if (d ∪ e).card=1∧mj m (d ∪ e)=d ∪ e
    then (m.elim p (fun _ => p - 1))⁻¹ else 0
lemma m0c {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : Finset ι→ℝ) :
    (∑ d : Finset ι,m7 p ∅ d*f d)=f ∅ := by
  rw [Finset.sum_eq_single ∅]
  · simp [m7]
  · intro d _ hd
    have hn : ¬d ⊆ ∅ := fun h => hd (Finset.subset_empty.mp h)
    simp [m7,hn]
  · simp
lemma mK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i : ι) (f : Finset ι→ℝ) :
    (∑ d : Finset ι,m7 p {i} d*f d)=(p - 1)⁻¹*(f ∅ - p*f {i}):=by
  classical
  rw [← Finset.sum_subset (s₁:=(Finset.univ.filter (fun d : Finset ι => d ⊆ {i})))
    (Finset.filter_subset _ _)]
  · have he : (Finset.univ.filter (fun d : Finset ι => d ⊆ {i})) = {∅,{i}}:=by
      ext d
      simp only [z8,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hd
        by_cases hi : i∈d
        · exact Or.inr (Finset.Subset.antisymm hd (Finset.singleton_subset_iff.mpr hi))
        · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
            (fun j hj => hi ((Finset.mem_singleton.mp (hd hj)) ▸ hj)))
      · rintro (rfl | rfl) <;> simp
    rw [he, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [m7]
    ring
  · intro d _ hd
    have hn : ¬ d ⊆ {i}:=fun h => hd (z8.mpr ⟨Finset.mem_univ _,h⟩)
    simp [m7,hn]
lemma mP {ι : Type*} [DecidableEq ι] (m : Option ι) (i : ι) :
    mj m {i}=if some i=m then ∅ else {i}:=by
  by_cases h : some i=m
  · subst m
    simp [mj]
  · cases m with
    | none => simp [mj]
    | some j =>
      rw [if_neg h]
      ext a
      have hij : i ≠ j:=fun he => h (congrArg some he)
      simp [mj,Finset.mem_erase,Finset.mem_singleton,and_iff_right_of_imp
        (fun ha : a=i => ha ▸ hij)]
lemma mQ {ι : Type*} [DecidableEq ι] (p : ℝ) (m : Option ι) :
    m8 p m (∅ : Finset ι) ∅ = 1 := by simp [m8]
lemma mw {ι : Type*} [DecidableEq ι] (p : ℝ) (m : Option ι)
    {d e : Finset ι} {i : ι} (h : d ∪ e = {i}) :
    m8 p m d e=if some i=m then 0 else (m.elim p (fun _ => p - 1))⁻¹:=by
  unfold m8
  rw [h,mP]
  by_cases hi : some i=m <;> simp [hi]
lemma m2k {ι : Type*} [DecidableEq ι] (p : ℝ) (m : Option ι)
    {i j : ι} (hij : i ≠ j) :
    m8 p m {i} {j}=0:=by
  have htwo : ({i} ∪ {j} : Finset ι).card=2:=by
    rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using hij)]
    simp
  have he : ({i} ∪ {j} : Finset ι) ≠ ∅ := fun h => by simp [h] at htwo
  unfold m8
  rw [if_neg he, if_neg (fun h => by have := h.1; omega)]
lemma m2q {ι : Type*} [DecidableEq ι] (p : ℝ) (m : Option ι)
    (d e : Finset ι) :
    m8 p m d e=m8 p m e d:=by
  unfold m8
  rw [Finset.union_comm]
lemma m0G {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (m : Option ι) (a b : Finset ι) :
    (∑ d : Finset ι,∑ e : Finset ι,m7 p a d*m7 p b e *
      m8 p m d e)=mv p m (a,b):=by
  classical
  by_cases ha : a.card≤1
  · by_cases hb : b.card≤1
    · let q:=m.elim p (fun _ => p - 1)
      let M:=m8 p m
      let C:=m7 (ι:=ι) p
      have hsum : (∑ d : Finset ι,∑ e : Finset ι,C a d*C b e*M d e) =
          ∑ d : Finset ι,C a d*(∑ e : Finset ι,C b e*M d e):=by
        refine z4 rfl (fun d _ => ?_)
        simp only [Finset.mul_sum,mul_assoc]
      change (∑ d : Finset ι,∑ e : Finset ι,C a d*C b e*M d e)=_
      rw [hsum]
      rcases m0A ha with (rfl | ⟨i, rfl⟩) <;>
        rcases m0A hb with (rfl | ⟨j, rfl⟩)
      · cases m <;> simp [C,M,m0c,mQ,mv,mj]
      · dsimp only [C,M]
        rw [m0c,mK,mQ,
          mw p m (by simp : (∅ : Finset ι) ∪ {j} = {j})]
        by_cases h : some j=m <;>
          simp [mv, mP, h, show mj m (∅ : Finset ι) = ∅ by cases m <;> simp [mj],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C,M]
        rw [mK]
        simp_rw [m0c]
        rw [mQ, mw p m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases h : some i=m <;>
          simp [mv, mP, h, show mj m (∅ : Finset ι) = ∅ by cases m <;> simp [mj],
            div_eq_mul_inv] <;> ring_nf <;> simp
      · dsimp only [C,M]
        rw [mK]
        simp_rw [mK]
        rw [mQ,
          mw p m (by simp : (∅ : Finset ι) ∪ {j} = {j}),
          mw p m (by simp : ({i} : Finset ι) ∪ ∅ = {i})]
        by_cases hij : i=j
        · subst j
          rw [mw p m (by simp : ({i} : Finset ι) ∪ {i} = {i})]
          by_cases hi : some i=m <;>
            simp [mv,mP,hi,div_eq_mul_inv,pow_succ] <;> ring
        · rw [m2k p m hij]
          by_cases hi : some i=m <;> by_cases hj : some j=m
          · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
          all_goals simp [mv,mP,hi,hj,Ne.symm hij,Finset.inter_singleton,
            div_eq_mul_inv,pow_succ] <;> ring
    · simp [m7,mv,hb]
  · simp [m7,mv,ha]
noncomputable def m5 {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p : β→ℝ) (y : (β→Finset ι)→ℝ)
    (d : β→Finset ι) : ℝ :=
  ∑ r : β→Finset ι,y r*∏ j : β,m7 (p j) (r j) (d j)
def m22 (β ι : Type*) :
    ((β→Finset ι) × (β→Finset ι)) ≃ (β→Finset ι × Finset ι) where
  toFun d j:=(d.1 j,d.2 j)
  invFun z:=(fun j => (z j).1,fun j => (z j).2)
  left_inv d:=Prod.ext rfl rfl
  right_inv z:=funext (fun _ => Prod.eta _)
lemma m0L {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p : β→ℝ) (y : (β→Finset ι)→ℝ) (m : Option ι) :
    (∑ d : β→Finset ι,∑ e : β→Finset ι,
      m5 p y d*m5 p y e *
        ∏ j : β,m8 (p j) m (d j) (e j)) =
      ∑ a : β→Finset ι × Finset ι,y (fun j => (a j).1)*y (fun j => (a j).2) *
        ∏ j : β,mv (p j) m (a j):=by
  classical
  rw [← Fintype.sum_prod_type' (fun (d e : β→Finset ι) =>
    m5 p y d*m5 p y e *
      ∏ j : β,m8 (p j) m (d j) (e j))]
  calc
    (∑ d : (β→Finset ι) × (β→Finset ι),m5 p y d.1 *
      m5 p y d.2*∏ j : β,m8 (p j) m (d.1 j) (d.2 j)) =
        ∑ z : β→Finset ι × Finset ι,
          m5 p y (fun j => (z j).1)*m5 p y (fun j => (z j).2) *
            ∏ j : β,m8 (p j) m (z j).1 (z j).2:=by
      exact Fintype.sum_equiv (m22 β ι) _ _ (fun _ => rfl)
    _=∑ r : β→Finset ι,∑ s : β→Finset ι,y r*y s *
        ∏ j : β,mv (p j) m (r j,s j):=by
      unfold m5
      rw [m04 y y
        (fun j r (z : Finset ι × Finset ι) => m7 (p j) r z.1)
        (fun j s (z : Finset ι × Finset ι) => m7 (p j) s z.2)
        (fun j z => m8 (p j) m z.1 z.2)]
      refine z4 rfl (fun r _ => z4 rfl (fun s _ => ?_))
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Fintype.sum_prod_type]
      exact m0G (p j) m (r j) (s j)
    _=_:=by
      rw [← Fintype.sum_prod_type' (fun (r s : β→Finset ι) =>
        y r*y s*∏ j : β,mv (p j) m (r j,s j))]
      exact Fintype.sum_equiv (m22 β ι) _ _ (fun _ => rfl)
def m0s {β ι : Type*} [Fintype β] [DecidableEq ι]
    (a : β→Finset ι) (i : ι) : Finset β :=
  Finset.univ.filter (fun p => i∈a p)
def m9 {T : Finset ℕ} {ι : Type*} [DecidableEq ι]
    (a : T→Finset ι) : Finset T :=
  Finset.univ.filter (fun p => a p ≠ ∅)
lemma m1T {T : Finset ℕ}
    (hT : ∀ p∈T,0<p) {s t : Finset T} (hst : s⊆t) :
    m0 s≤m0 t :=
  Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _ => hT p p.2)
lemma m1o {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ℕ} (hT : ∀ p∈T,0<p) (a : T→Finset ι) :
    m0 (m9 a) ≤
      ∏ i : ι,m0 (m0s a i):=by
  classical
  unfold m0 m9 m0s
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_le_prod' (fun p _ => ?_)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]
  by_cases h : a p = ∅
  · simp [h]
  · rw [if_pos h]
    have hc : 1≤(a p).card:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    exact (pow_one (p : ℕ)).symm.trans_le
      (Nat.pow_le_pow_right (hT p p.2) hc)
noncomputable def md {T : Finset ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (R : ℝ) (c : (ι→Fin L)→ℝ) (a : T→Finset ι) : ℝ :=
  mE R c (fun i => m0 (m0s a i))
lemma m0B {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p∈T,0<p) {L : ℕ} (hL : 0<L) {R : ℝ} (hR : 1≤R)
    (c : (ι→Fin L)→ℝ) (hc : ∀ a,L<∑ i,((a i).val+1)→c a=0)
    {r : T→Finset ι} (hr : md R c r ≠ 0) :
    (m0 (m9 r) : ℝ)≤R:=by
  by_contra! h
  apply hr
  unfold md
  apply m1I hL hR c hc
  apply h.trans_le
  rw [← Nat.cast_prod]
  exact_mod_cast m1o hT r
lemma m0e {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p∈T,0<p) (y : (T→Finset ι)→ℝ) (R : ℝ)
    (hy : ∀ r,y r ≠ 0→(m0 (m9 r) : ℝ)≤R)
    {d : T→Finset ι} (hd : m5 (fun p : T => (p : ℕ)) y d ≠ 0) :
    (∀ p,(d p).card≤1)∧(m0 (m9 d) : ℝ)≤R:=by
  classical
  obtain ⟨r,hr⟩ : ∃ r : T→Finset ι,y r*∏ p : T,
      m7 (p : ℕ) (r p) (d p) ≠ 0:=by
    by_contra! hh
    exact hd (Finset.sum_eq_zero (fun r _ => hh r))
  have hr₁ : ∀ p : T,(r p).card≤1∧d p⊆r p:=by
    intro p
    by_contra h
    have hzero : m7 (p : ℕ) (r p) (d p)=0:=if_neg h
    exact hr (by rw [Finset.prod_eq_zero (Finset.mem_univ p) hzero, mul_zero])
  have hr₂ : y r ≠ 0 := fun h => hr (by rw [h, zero_mul])
  have hsub : m9 d⊆m9 r:=by
    intro p hp
    have hd':=(z8.mp hp).2
    apply z8.mpr
    refine ⟨Finset.mem_univ _,fun he => ?_⟩
    exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
  exact ⟨fun p => (Finset.card_le_card (hr₁ p).2).trans (hr₁ p).1,
    (Nat.cast_le.mpr (m1T hT hsub)).trans (hy r hr₂)⟩
noncomputable def mF (W L : ℕ) (R : ℝ) : ℝ :=
  ((W.totient : ℝ) / (W : ℝ))*Real.log R / (L : ℝ)
lemma m1J {W L : ℕ} (hW : 0<W) (hL : 0<L) {R : ℝ} (hR : 1<R) :
    0<mF W L R :=
  div_pos (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW))
    (Real.log_pos hR)) (Nat.cast_pos.mpr hL)
lemma m06 {W L : ℕ} (hW : 0<W) (hL : 0<L) :
    Tendsto (mF W L) atTop atTop:=by
  have hρ : (0 : ℝ)<W.totient / (W : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)) (Nat.cast_pos.mpr hW)
  have ht:=Real.tendsto_log_atTop.const_mul_atTop hρ
  exact ht.atTop_div_const (Nat.cast_pos.mpr hL)
lemma m0i {W L : ℕ} (hW : 0<W) (j : Fin L) :
    Tendsto (fun R : ℝ => mN W R j / mF W L R) atTop (𝓝 1):=by
  obtain ⟨C,_,hC⟩:=m2j hW
  have hL : 0<L:=Nat.zero_lt_of_lt j.isLt
  have habs : ∀ᶠ R : ℝ in atTop,|mN W R j - mF W L R|≤C:=by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hC R hR j
  have ht : Tendsto (fun R : ℝ =>
      (mN W R j - mF W L R) / mF W L R) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (habs.mono (fun t h => (abs_le.mp h).1))
      (habs.mono (fun t h => (abs_le.mp h).2))
      (m06 hW hL)
  have ht':=ht.add (tendsto_const_nhds (x:=(1 : ℝ)) (f:=(atTop : Filter ℝ)))
  have he : (fun R : ℝ => (mN W R j - mF W L R) / mF W L R+1)
      =ᶠ[atTop] (fun R : ℝ => mN W R j / mF W L R):=by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    rw [sub_div,div_self (m1J hW hL hR).ne',sub_add_cancel]
  simpa only [zero_add] using ht'.congr' he
def mB {ι : Type*} [Fintype ι] (m : Option ι) : ℕ :=
  Fintype.card ι+m.elim 0 (fun _ => 1)
lemma m1p {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι→Fin L)→ℝ) (m : Option ι) (u : ℝ) (x : Fin L→ℝ) :
    m3 c m (fun j => u*x j) =
      u ^ mB m*m3 c m x:=by
  classical
  have hprod : (∏ i : ι,u*(if some i=m then u else 1))=u ^ mB m:=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    cases m with
    | none => simp [mB]
    | some j =>
      rw [show (∏ i : ι,if some i=some j then u else 1)=u by
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ h
          simp [h]
        · simp]
      simp [mB,pow_succ]
  unfold m3
  simp only [Finset.mul_sum]
  refine z4 rfl (fun a _ => z4 rfl (fun b _ => ?_))
  have hpoint : ∀ i : ι,
      (if some i=m then (u*x (a i))*(u*x (b i))
        else if a i=b i then u*x (a i) else 0) =
      (u*(if some i=m then u else 1)) *
        (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):=by
    intro i
    by_cases hi : some i=m
    · simp only [hi,if_true]
      ring
    · by_cases hab : a i=b i <;> simp [hi,hab]
  simp only [hpoint,Finset.prod_mul_distrib,hprod]
  ring
lemma m0Y {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W L : ℕ} (hW : 0<W) (c : (ι→Fin L)→ℝ) (m : Option ι) :
    Tendsto (fun R : ℝ => m3 c m (fun j => mN W R j / mF W L R))
      atTop (𝓝 (m3 c m (fun _ => 1))):=by
  unfold m3
  apply tendsto_finsetSum _ (fun a _ => ?_)
  apply tendsto_finsetSum _ (fun b _ => ?_)
  apply Tendsto.const_mul
  apply tendsto_finsetProd _ (fun i _ => ?_)
  have h₁:=m0i hW (a i)
  have h₂:=m0i hW (b i)
  by_cases hi : some i=m
  · simpa only [hi,if_true] using h₁.mul h₂
  · by_cases hab : a i=b i
    · simpa only [hi,if_false,hab,if_true] using h₁
    · simpa only [hi,if_false,hab] using
        (tendsto_const_nhds (x:=(0 : ℝ)) (f:=(atTop : Filter ℝ)))
lemma m0Z {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι→Fin L)→ℝ) :
    m3 c (none : Option ι) (fun _ => 1)=∑ a : ι→Fin L,(c a) ^ 2:=by
  classical
  unfold m3
  simp only [Option.some_ne_none,if_false]
  refine z4 rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [pow_two]
  · intro b _ hb
    have hne : ¬ ∀ i,a i=b i:=fun h => hb (funext h).symm
    obtain ⟨i,hi⟩:=not_forall.mp hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi),mul_zero]
  · simp
lemma m1x {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    (a : ι→σ) (m : ι) (c : (ι→σ)→ℝ) :
    (∑ b∈(Finset.univ : Finset (ι→σ)).filter (fun b => ∀ i,i ≠ m→a i=b i),c b) =
      ∑ j : σ,c (Function.update a m j):=by
  classical
  refine Finset.sum_nbij' (fun b : ι→σ => b m) (Function.update a m) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro j _
    exact z8.mpr ⟨Finset.mem_univ _,fun i hi => (Function.update_of_ne hi j a).symm⟩
  · intro b hb
    funext i
    by_cases hi : i=m
    · subst i
      simp
    · rw [Function.update_of_ne hi]
      exact (z8.mp hb).2 i hi
  · simp
  · intro b hb
    congr
    funext i
    by_cases hi : i=m
    · subst i
      simp
    · rw [Function.update_of_ne hi]
      exact ((z8.mp hb).2 i hi).symm
lemma m10 {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (c : (ι→Fin L)→ℝ) (m : ι) (j₀ : Fin L) :
    m3 c (some m) (fun _ => 1) =
      ∑ a∈(Finset.univ : Finset (ι→Fin L)).filter (fun a => a m=j₀),
        (∑ j : Fin L,c (Function.update a m j)) ^ 2:=by
  classical
  unfold m3
  have hprod (a b : ι→Fin L) :
      (∏ i : ι,(if some i=some m then (1 : ℝ)*1 else if a i=b i then 1 else 0)) =
        if ∀ i,i ≠ m→a i=b i then 1 else 0:=by
    by_cases h : ∀ i,i ≠ m→a i=b i
    · rw [if_pos h]
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i=m
      · simp [hi]
      · simp [hi,h i hi]
    · rw [if_neg h]
      obtain ⟨i,hh⟩:=not_forall.mp h
      have hi : i ≠ m:=fun he => hh (fun hn => (hn he).elim)
      have hab : a i ≠ b i:=fun he => hh (fun _ => he)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hab])
  change (∑ a : ι→Fin L,∑ b : ι→Fin L,c a*c b *
    ∏ i : ι,(if some i=some m then (1 : ℝ)*1 else if a i=b i then 1 else 0))=_
  simp_rw [hprod,mul_assoc,← Finset.mul_sum]
  have hinner (a : ι→Fin L) :
      (∑ b : ι→Fin L,c b*(if ∀ i,i ≠ m→a i=b i then 1 else 0)) =
        ∑ j : Fin L,c (Function.update a m j):=by
    simp only [mul_ite,mul_one,mul_zero]
    rw [← Finset.sum_filter]
    exact m1x a m c
  simp_rw [hinner]
  let U:=(Finset.univ : Finset (ι→Fin L)).filter (fun a => a m=j₀)
  let e : (ι→Fin L) ≃ U × Fin L :=
    { toFun := fun a => (⟨Function.update a m j₀, by simp [U]⟩, a m)
      invFun:=fun af => Function.update af.1 m af.2
      left_inv:=fun a => by
        funext i
        by_cases hi : i=m <;> simp [hi,Function.update_of_ne]
      right_inv:=fun af => by
        apply Prod.ext
        · apply Subtype.ext
          funext i
          have ha : (af.1 : ι→Fin L) m=j₀:=(z8.mp af.1.2).2
          by_cases hi : i=m <;> simp [hi,ha,Function.update_of_ne]
        · simp }
  have heq : (∑ a : ι→Fin L,c a*∑ j : Fin L,c (Function.update a m j)) =
      ∑ af : U × Fin L,c (Function.update af.1 m af.2) *
        ∑ j : Fin L,c (Function.update af.1 m j):=by
    apply Fintype.sum_equiv e
    intro a
    change c a*(∑ j : Fin L,c (Function.update a m j)) =
      c (Function.update (Function.update a m j₀) m (a m)) *
        ∑ j : Fin L,c (Function.update (Function.update a m j₀) m j)
    simp [Function.update_idem]
  rw [heq,Fintype.sum_prod_type]
  change _=∑ a∈U,_
  rw [Finset.sum_subtype U (fun _ => Iff.rfl)]
  refine z4 rfl (fun a _ => ?_)
  change (∑ y : Fin L,c (Function.update (a : ι→Fin L) m y) *
    ∑ j : Fin L,c (Function.update (a : ι→Fin L) m j))=_
  rw [← Finset.sum_mul,pow_two]
lemma m1e {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 2≤p) (d : Finset ι) :
    (∑ r : Finset ι,|m7 p r d|)≤(1+(p - 1)⁻¹) ^ Fintype.card ι:=by
  classical
  let w:=(p - 1)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (by linarith)
  by_cases hd : d.card≤1
  · rcases m0A hd with (rfl | ⟨i, rfl⟩)
    · rw [← m0k w]
      refine z5 (fun r _ => ?_)
      unfold m7
      split
      · rw [Finset.card_empty,pow_zero,mul_one,abs_of_nonneg (pow_nonneg hw _)]
      · rw [abs_zero]
        exact pow_nonneg hw _
    · rw [Finset.sum_eq_single ({i} : Finset ι)]
      · have he : w*p=1+w:=by
          unfold w
          field_simp [show p - 1 ≠ 0 by linarith]
          ring
        simp only [m7,Finset.card_singleton,le_refl,Finset.Subset.rfl,and_self,
          if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p - 1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
        change w*p≤(1+w) ^ Fintype.card ι
        rw [he]
        apply le_self_pow₀ (by linarith)
        exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
      · intro r _ hr
        have h : ¬ (r.card≤1∧({i} : Finset ι)⊆r):=by
          rintro ⟨hc,hsub⟩
          exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
        rw [m7,if_neg h,abs_zero]
      · simp
  · have hz : ∀ r : Finset ι,m7 p r d=0:=by
      intro r
      unfold m7
      rw [if_neg (fun h => hd ((Finset.card_le_card h.2).trans h.1))]
    simp only [hz,abs_zero,Finset.sum_const_zero]
    exact pow_nonneg (by linarith) _
lemma m1f {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p∈T,2≤p) (y : (T→Finset ι)→ℝ) {C : ℝ} (hC : 0≤C)
    (hy : ∀ r,|y r|≤C) (d : T→Finset ι) :
    |m5 (fun p : T => (p : ℕ)) y d| ≤
      C*(∏ p : T,(1+m4 p)) ^ Fintype.card ι:=by
  classical
  unfold m5
  calc
      _≤∑ r : T→Finset ι,|y r*∏ p : T,m7 (p : ℕ) (r p) (d p)| :=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑ r : T→Finset ι,C*∏ p : T,|m7 (p : ℕ) (r p) (d p)|:=by
        refine z5 (fun r _ => ?_)
        rw [abs_mul,Finset.abs_prod]
        exact z1 (hy r) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      _=C*∏ p : T,(∑ a : Finset ι,|m7 (p : ℕ) a (d p)|):=by
        rw [← Finset.mul_sum,← Fintype.prod_sum (fun (p : T) (r : Finset ι) =>
          |m7 (p : ℕ) r (d p)|)]
      _≤_:=by
        rw [← Finset.prod_pow]
        apply z0 _ hC
        refine Finset.prod_le_prod (fun p _ => zf (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
        exact m1e (by exact_mod_cast hT p p.2) (d p)
lemma m0Q {T : Finset ℕ} (hT : ∀ p∈T,0<p)
    (s t : Finset T) :
    m0 (s ∪ t)≤m0 s*m0 t:=by
  classical
  have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p : T => (p : ℕ))
  change m0 (s ∪ t)*m0 (s ∩ t) =
    m0 s*m0 t at he
  rw [← he]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun p _ => hT p p.2))
lemma m1q {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p∈T,2≤p) {R : ℝ} (hR : 0≤R) (S : Finset (T→Finset ι))
    (hS : ∀ d∈S,(∀ p,(d p).card≤1)∧(m0 (m9 d) : ℝ)≤R) :
    (S.card : ℝ)≤R*(∏ p : T,(1+m4 p)) ^ Fintype.card ι:=by
  classical
  let g : T→Finset ι→ℝ:=fun p d => (m4 p) ^ d.card
  have hlocal : ∀ p : T,0≤m4 p:=by
    intro p
    have h : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT p p.2
    exact inv_nonneg.mpr (by linarith)
  calc
    _ = ∑ _d ∈ S, (1 : ℝ) := by simp
    _≤∑ d∈S,R*∏ p : T,g p (d p):=by
      refine z5 (fun d hd => ?_)
      obtain ⟨hvalid,hR'⟩:=hS d hd
      have hpos : (0 : ℝ)<m0 (m9 d):=by
        exact Nat.cast_pos.mpr (Finset.prod_pos (fun p _ => by have := hT p p.2; omega))
      have hprod : ((m0 (m9 d) : ℕ) : ℝ)⁻¹≤∏ p : T,g p (d p):=by
        rw [m0,Nat.cast_prod,← Finset.prod_inv_distrib,m9,Finset.prod_filter]
        refine Finset.prod_le_prod (fun p _ => by split <;> positivity) (fun p _ => ?_)
        by_cases hp : d p = ∅
        · simp [hp,g]
        · have hc : (d p).card=1:=le_antisymm (hvalid p)
            (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hp))
          simp only [if_pos hp,g,hc,pow_one]
          have h : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast hT p p.2
          exact inv_anti₀ (by linarith) (by linarith)
      calc
        1=(m0 (m9 d) : ℝ) *
            (m0 (m9 d) : ℝ)⁻¹:=(mul_inv_cancel₀ hpos.ne').symm
        _≤R*(∏ p : T,g p (d p)):=mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
    _≤∑ d : T→Finset ι,R*∏ p : T,g p (d p) :=
      z2 (Finset.subset_univ _) (fun d _ _ =>
        mul_nonneg hR (Finset.prod_nonneg (fun p _ => pow_nonneg (hlocal p) _)))
    _=_:=by
      rw [← Finset.mul_sum,← Fintype.prod_sum g,← Finset.prod_pow]
      simp only [g,m0k]
noncomputable def mh {ι : Type*} {T : Finset ℕ}
    (h : ι→ℕ) (n : ℕ) (d : T→Finset ι) : ℝ:=by
  classical
  exact if ∀ p : T,∀ i∈d p,(p : ℕ) ∣ n+h i then 1 else 0
lemma m1K {ι : Type*} [DecidableEq ι] {T : Finset ℕ}
    (h : ι→ℕ) (n : ℕ) (d e : T→Finset ι) :
    mh h n d*mh h n e =
      mh h n (fun p => d p ∪ e p):=by
  classical
  have he : (∀ p : T,∀ i∈d p ∪ e p,(p : ℕ) ∣ n+h i) ↔
      (∀ p : T,∀ i∈d p,(p : ℕ) ∣ n+h i)∧(∀ p : T,∀ i∈e p,(p : ℕ) ∣ n+h i):=by
    constructor
    · exact fun hh => ⟨fun p i hi => hh p i (Finset.mem_union_left _ hi),
        fun p i hi => hh p i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨hd,he⟩ p i hi
      exact (Finset.mem_union.mp hi).elim (hd p i) (he p i)
  unfold mh
  by_cases hd : ∀ p : T,∀ i∈d p,(p : ℕ) ∣ n+h i
  · by_cases he' : ∀ p : T,∀ i∈e p,(p : ℕ) ∣ n+h i
    · rw [if_pos hd,if_pos he',if_pos (he.mpr ⟨hd,he'⟩),one_mul]
    · rw [if_pos hd,if_neg he',if_neg (fun h => he' (he.mp h).2),mul_zero]
  · rw [if_neg hd,if_neg (fun h => hd (he.mp h).1),zero_mul]
noncomputable def mm {ι : Type*} (h : ι→ℕ) (m : Option ι) (n : ℕ) : ℝ :=
  m.elim 1 (fun i => m0z (n+h i))
noncomputable def mR {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (h : ι→ℕ) (coeff : (T→Finset ι)→ℝ) (n : ℕ) : ℝ :=
  ∑ d : T→Finset ι,coeff d*mh h n d
lemma m1a {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ℕ} (h : ι→ℕ) (coeff : (T→Finset ι)→ℝ) (S : Finset ℕ) (m : Option ι) :
    (∑ n∈S,mR h coeff n ^ 2*mm h m n) =
      ∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e *
        ∑ n∈S,mh h n (fun p => d p ∪ e p)*mm h m n:=by
  classical
  calc
    _=∑ n∈S,∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e *
          (mh h n (fun p => d p ∪ e p)*mm h m n):=by
      refine z4 rfl (fun n _ => ?_)
      rw [pow_two,mR,Finset.sum_mul_sum,Finset.sum_mul]
      simp only [Finset.sum_mul]
      refine z4 rfl (fun d _ => z4 rfl (fun e _ => ?_))
      rw [← m1K]
      ring
    _=_:=by
      rw [Finset.sum_comm]
      refine z4 rfl (fun d _ => ?_)
      rw [Finset.sum_comm]
      refine z4 rfl (fun e _ => ?_)
      rw [Finset.mul_sum]
def mo {ι : Type*} [DecidableEq ι] {T : Finset ℕ}
    (W : ℕ) (d : T→Finset ι) : ℕ :=
  W*m0 (m9 d)
lemma m0v {W : ℕ} {T : Finset ℕ}
    (hp : ∀ p∈T,p.Prime) (hndvd : ∀ p∈T,¬ p ∣ W) (s : Finset T) :
    (W*m0 s).totient=W.totient*∏ p∈s,((p : ℕ) - 1):=by
  let e : T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
  have hmap : m0 s = ∏ p ∈ s.map e, p := by rw [Finset.prod_map]; rfl
  have hprime : ∀ p∈s.map e,p.Prime:=by
    intro p pp
    obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp pp
    exact hp p p.2
  have hcop : W.Coprime (m0 s) :=
    Nat.Coprime.prod_right (fun p _ => ((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
  rw [Nat.totient_mul hcop,hmap,Nat.totient_eq_div_primeFactors_mul (∏ p∈s.map e,p),
    Nat.primeFactors_prod hprime,Nat.div_self (Finset.prod_pos (fun p hp => (hprime p hp).pos)),
    one_mul,Finset.prod_map]
  rfl
lemma m27 {ι : Type*} [DecidableEq ι] {W : ℕ} {T : Finset ℕ}
    (hW : 0<W) (hp : ∀ p∈T,p.Prime) (d : T→Finset ι) :
    0<mo W d :=
  Nat.mul_pos hW (Finset.prod_pos (fun p _ => (hp p p.2).pos))
noncomputable def mC {ι : Type*} (h : ι→ℕ) (m : Option ι)
    (x y : ℝ) (q : ℕ) : ℝ :=
  m.elim 2 (fun i => m1 (y+h i) q+m1 (x+h i) q)
lemma m1U {ι : Type*} (h : ι→ℕ) (m : Option ι)
    (x y : ℝ) (q : ℕ) : 0≤mC h m x y q:=by
  cases m with
  | none => norm_num [mC]
  | some i => exact add_nonneg (me _ _) (me _ _)
lemma m1g {ι : Type*} [DecidableEq ι] {W ν : ℕ}
    (hW : 0<W) (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W)
    {R x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hRx : R≤x)
    (hsep : ∀ p∈m2 W R,Function.Injective (fun i => h i % p))
    (m : Option ι) (d : m2 W R→Finset ι) :
    |(∑ n∈(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
      mh h n d*mm h m n) -
      ((y - x) / (m.elim (W : ℝ) (fun _ => (W.totient : ℝ)))) *
      (∏ p : m2 W R,m8 (p : ℕ) m (d p) ∅)| ≤
      mC h m x y (mo W d):=by
  classical
  let T:=m2 W R
  let P:=m9 d
  let Q:=mo W d
  let I:=(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
  let e : T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
  have hp : ∀ p∈T,p.Prime:=fun p hp => mf hp
  have hn : ∀ p∈T,¬ p ∣ W:=fun p hp => mG hp
  by_cases hg : ∀ p : T,(d p).card≤1∧mj m (d p)=d p
  · let iₚ : (p : T)→p∈P→ι:=fun p hp =>
      (Finset.nonempty_iff_ne_empty.mpr (z8.mp hp).2).choose
    have hip (p : T) (hp : p∈P) : iₚ p hp∈d p :=
      (Finset.nonempty_iff_ne_empty.mpr (z8.mp hp).2).choose_spec
    let a : ℕ→ℕ:=fun p =>
      if hp : p∈T then if hs : (⟨p,hp⟩ : T)∈P then h (iₚ _ hs) else 0 else 0
    have ha (p : T) (hs : p∈P) : a p=h (iₚ p hs):=by
      unfold a
      rw [dif_pos p.2,dif_pos hs]
    have hQ : Q=W*∏ p∈P.map e,p:=by
      rw [Finset.prod_map]
      rfl
    obtain ⟨z,hz⟩:=m21 (ν:=ν) hW (P.map e)
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hp'; exact hp p p.2)
      (fun p hp' => by obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hp'; exact hn p p.2) a
    rw [← hQ] at hz
    have hroot : ∀ n : ℕ,
        (∀ p : T,∀ j∈d p,(p : ℕ) ∣ n+h j) ↔
          ∀ p∈P.map e,p ∣ n+a p:=by
      intro n
      constructor
      · intro hh p hp'
        obtain ⟨p,hs,rfl⟩:=Finset.mem_map.mp hp'
        change (p : ℕ) ∣ n+a p
        rw [ha p hs]
        exact hh p _ (hip p hs)
      · intro hh p j hj
        have hs : p∈P:=z8.mpr ⟨Finset.mem_univ _,
          fun h => by simpa [h] using hj⟩
        have hdiv:=hh p (Finset.mem_map_of_mem _ hs)
        rw [ha p hs] at hdiv
        rwa [Finset.card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
    have hsum : (∑ n∈I,mh h n d*mm h m n) =
        ∑ n∈(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]),mm h m n:=by
      have heq : I.filter (fun n => ∀ p : T,∀ j∈d p,(p : ℕ) ∣ n+h j) =
          (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):=by
        ext n
        simp only [I,z8,hroot,hz,and_assoc]
      simp only [mh,ite_mul,one_mul,zero_mul]
      rw [← Finset.sum_filter,heq]
    have hmean : (∏ p : T,m8 (p : ℕ) m (d p) ∅) =
        ∏ p∈P,(m.elim (p : ℝ) (fun _ => (p : ℝ) - 1))⁻¹:=by
      rw [show P=Finset.univ.filter (fun p => d p ≠ ∅) from rfl,Finset.prod_filter]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      by_cases hu : d p = ∅
      · simp [hu,mQ]
      · have hc : (d p).card=1:=le_antisymm (hg p).1
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu))
        simp [m8,hu,hc,(hg p).2]
    rw [hsum,hmean]
    have hQpos:=m27 hW hp d
    cases m with
    | none =>
      simp only [mm,mC,Option.elim_none,Finset.sum_const,nsmul_eq_mul,mul_one]
      have hscale : (y - x) / (W : ℝ)*∏ p∈P,(↑(p : ℕ) : ℝ)⁻¹=(y - x) / (Q : ℝ):=by
        rw [Finset.prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
        congr 1
        simp only [Q,mo,m0,P,Nat.cast_mul,Nat.cast_prod]
      rw [hscale]
      exact m1S hx hxy hQpos
    | some j =>
      simp only [mm,mC,Option.elim_some]
      have hscale : (y - x) / (W.totient : ℝ)*∏ p∈P,((↑(p : ℕ) : ℝ) - 1)⁻¹ =
          (y - x) / (Q.totient : ℝ):=by
        rw [Finset.prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
        congr 1
        rw [show Q=W*m0 P from rfl,m0v hp hn,
          Nat.cast_mul,Nat.cast_prod]
        congr 1
        apply congrArg (fun x : ℝ => (W.totient : ℝ)*x)
        exact Finset.prod_congr rfl (fun p _ => by rw [Nat.cast_sub (hp p p.2).one_le, Nat.cast_one])
      rw [hscale]
      apply m1d hx hxy hQpos
      change (z+h j).Coprime Q
      rw [hQ]
      have hzm:=(hz z).mp (Nat.ModEq.refl _)
      apply m19 _ (fun p hp' => by
        obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp hp'
        exact hp p p.2) (fun p hp' => by
        obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp hp'
        exact hn p p.2) a hzm (hcop j)
      intro p hs
      obtain ⟨p,hp',rfl⟩:=Finset.mem_map.mp hs
      change a p % (p : ℕ) ≠ h j % (p : ℕ)
      rw [ha p hp']
      intro he
      have hj : iₚ p hp'=j:=hsep p p.2 he
      have hi:=hip p hp'
      rw [hj,← (hg p).2,m1v] at hi
      exact hi.1 rfl
  · obtain ⟨p,hpbad⟩:=not_forall.mp hg
    have hne : d p ≠ ∅ := by
      intro h
      apply hpbad
      rw [h]
      cases m <;> simp [mj]
    have hpzero : m8 (p : ℕ) m (d p) ∅ = 0:=by
      simp only [m8,Finset.union_empty,if_neg hne]
      rw [if_neg (fun hh => hpbad ⟨hh.1.le,hh.2⟩)]
    have hzero : ∑ n∈I,mh h n d*mm h m n=0:=by
      refine Finset.sum_eq_zero (fun n hnI => ?_)
      by_cases hs : ∀ q : T,∀ i∈d q,(q : ℕ) ∣ n+h i
      · rw [mh,if_pos hs,one_mul]
        have hc : (d p).card≤1:=Finset.card_le_one.mpr (fun i hi j hj => by
          apply hsep p p.2
          exact Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (hs p i hi)).trans
            (Nat.modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
        have hmask : mj m (d p) ≠ d p:=fun he => hpbad ⟨hc,he⟩
        cases m with
        | none => exact (hmask rfl).elim
        | some j =>
          have hj : j∈d p:=by
            by_contra h
            exact hmask (Finset.erase_eq_of_notMem h)
          have hdvd:=hs p j hj
          have hnlarge : x<(n : ℝ) :=
            (Nat.floor_lt hx).mp (zb.mp (z8.mp hnI).1).1
          have hpR : ((p : ℕ) : ℝ)≤R :=
            (Nat.cast_le.mpr (zb.mp (Finset.mem_of_mem_filter _ p.2)).2).trans
              (Nat.floor_le (by
                by_contra! hneg
                have h0 := Nat.floor_eq_zero.mpr (show R < 1 by linarith)
                have hmem:=(zb.mp (Finset.mem_of_mem_filter _ p.2)).2
                have hpos:=(hp p p.2).pos
                omega))
          have hlt : (p : ℕ)<n+h j:=by
            have hpn : (p : ℕ) < n := by exact_mod_cast hpR.trans_lt (hRx.trans_lt hnlarge)
            omega
          have hnprime : ¬ (n+h j).Prime:=by
            intro hprime
            rcases (Nat.dvd_prime hprime).mp hdvd with h1 | he
            · exact (hp p p.2).ne_one h1
            · omega
          exact if_neg hnprime
      · rw [mh,if_neg hs,zero_mul]
    rw [hzero,Finset.prod_eq_zero (Finset.mem_univ p) hpzero,mul_zero,sub_zero,abs_zero]
    exact m1U _ _ _ _ _
lemma m1r {α : Type*} [Fintype α] (coeff : α→ℝ)
    (obs pred err : α × α→ℝ) {B : ℝ} (hB : 0≤B) (hc : ∀ d,|coeff d|≤B)
    (he : ∀ d,|obs d - pred d|≤err d) :
    |(∑ d : α × α,coeff d.1*coeff d.2*obs d) -
      ∑ d : α × α,coeff d.1*coeff d.2*pred d| ≤
      B ^ 2*∑ d∈(Finset.univ.filter (fun d => coeff d ≠ 0)) ×ˢ
        (Finset.univ.filter (fun d => coeff d ≠ 0)),err d:=by
  classical
  let S:=(Finset.univ : Finset α).filter (fun d => coeff d ≠ 0)
  let f : α × α→ℝ:=fun d => coeff d.1*coeff d.2*(obs d - pred d)
  have hdiff : (∑ d : α × α,coeff d.1*coeff d.2*obs d) -
      (∑ d : α × α,coeff d.1*coeff d.2*pred d)=∑ d : α × α,f d:=by
    rw [← Finset.sum_sub_distrib]
    exact z4 rfl (fun _ _ => (mul_sub ..).symm)
  rw [hdiff,← Finset.sum_subset (s₁:=S ×ˢ S) (s₂:=Finset.univ) (Finset.subset_univ _)]
  · calc
      _≤∑ d∈S ×ˢ S,|f d|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ d∈S ×ˢ S,B ^ 2*err d:=by
        refine z5 (fun d _ => ?_)
        simp only [f,abs_mul,pow_two]
        exact mul_le_mul (mul_le_mul (hc _) (hc _) (abs_nonneg _) hB) (he d) (abs_nonneg _)
          (mul_nonneg hB hB)
      _=_:=(Finset.mul_sum ..).symm
  · intro d _ hd
    have hzero : coeff d.1=0∨coeff d.2=0:=by
      by_contra! hn
      exact hd (Finset.mem_product.mpr ⟨z8.mpr ⟨Finset.mem_univ _,hn.1⟩,
        z8.mpr ⟨Finset.mem_univ _,hn.2⟩⟩)
    rcases hzero with h | h <;> simp [f, h]
lemma m28 {ι : Type*} [DecidableEq ι]
    (p : ℝ) (m : Option ι) (d e : Finset ι) :
    m8 p m d e=m8 p m (d ∪ e) ∅ := by
  simp only [m8,Finset.union_empty]
noncomputable def ms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ℕ) (R : ℝ) (y : (m2 W R→Finset ι)→ℝ) (m : Option ι) : ℝ :=
  ∑ a : m2 W R→Finset ι × Finset ι,y (fun p => (a p).1)*y (fun p => (a p).2) *
    ∏ p : m2 W R,mv (p : ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma m11 {ι : Type*} [Fintype ι] [DecidableEq ι] {W ν : ℕ}
    (hW : 0<W) (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W)
    {R x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hRx : R≤x)
    (hsep : ∀ p∈m2 W R,Function.Injective (fun i => h i % p))
    (a : (m2 W R→Finset ι)→ℝ)
    (m : Option ι) {B : ℝ} (hB : 0≤B)
    (hcoeff : ∀ d,|m5 (fun p : m2 W R => (p : ℕ)) a d|≤B) :
    let T:=m2 W R;
    let coeff:=m5 (fun p : T => (p : ℕ)) a;
    let S : Finset (T→Finset ι):=Finset.univ.filter (fun d => coeff d ≠ 0);
    let I:=(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]);
    |(∑ n∈I,mR h coeff n ^ 2*mm h m n) -
      ((y - x) / m.elim (W : ℝ) (fun _ => (W.totient : ℝ)))*ms W R a m| ≤
      B ^ 2*(∑ de∈S ×ˢ S,mC h m x y (mo W (fun p => de.1 p ∪ de.2 p))):=by
  classical
  dsimp only
  let T:=m2 W R
  let coeff:=m5 (fun p : T => (p : ℕ)) a
  let I:=(Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
  let F:=(y - x) / m.elim (W : ℝ) (fun _ => (W.totient : ℝ))
  let obs : (T→Finset ι) × (T→Finset ι)→ℝ:=fun de =>
    ∑ n∈I,mh h n (fun p => de.1 p ∪ de.2 p)*mm h m n
  let pred : (T→Finset ι) × (T→Finset ι)→ℝ:=fun de =>
    F*∏ p : T,m8 (p : ℕ) m (de.1 p) (de.2 p)
  let err : (T→Finset ι) × (T→Finset ι)→ℝ:=fun de =>
    mC h m x y (mo W (fun p => de.1 p ∪ de.2 p))
  have he : ∀ de,|obs de - pred de|≤err de:=by
    intro de
    unfold obs pred err
    have he' : (∏ p : T,m8 (p : ℕ) m (de.1 p) (de.2 p)) =
        ∏ p : T,m8 (p : ℕ) m (de.1 p ∪ de.2 p) ∅ :=
      Finset.prod_congr rfl (fun p _ => m28 _ _ _ _)
    rw [he']
    exact m1g hW h hcop hx hxy hRx hsep m _
  change |(∑ n∈I,mR h coeff n ^ 2*mm h m n) -
    F*ms W R a m|≤_
  rw [m1a,ms,← m0L]
  have hobs : (∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e*obs (d,e)) =
      ∑ de : (T→Finset ι) × (T→Finset ι),coeff de.1*coeff de.2*obs de :=
    (Fintype.sum_prod_type' (fun (d e : T→Finset ι) => coeff d*coeff e*obs (d,e))).symm
  have hpred : F*(∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e *
      ∏ p : T,m8 (p : ℕ) m (d p) (e p)) =
      ∑ de : (T→Finset ι) × (T→Finset ι),coeff de.1*coeff de.2*pred de:=by
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    exact z4 rfl (fun d _ => z4 rfl (fun e _ => by unfold pred; ring))
  change |(∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e*obs (d,e)) -
    F*(∑ d : T→Finset ι,∑ e : T→Finset ι,coeff d*coeff e *
      ∏ p : T,m8 (p : ℕ) m (d p) (e p))|≤_
  rw [hobs,hpred]
  exact m1r coeff obs pred err hB hcoeff he
lemma m1B {ι : Type*} [DecidableEq ι] {T : Finset ℕ}
    (d e : T→Finset ι) :
    m9 (fun p => d p ∪ e p)=m9 d ∪ m9 e:=by
  classical
  ext p
  simp [m9,Finset.union_eq_empty]
  tauto
lemma m09 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ℕ}
    (hT : ∀ p∈T,0<p) (S : Finset (T→Finset ι)) (W : ℕ) {R : ℝ}
    (hS : ∀ d∈S,(m0 (m9 d) : ℝ)≤R)
    (E : ℕ→ℝ) (hE : ∀ q,0≤E q) :
    (∑ de∈S ×ˢ S,E (mo W (fun p => de.1 p ∪ de.2 p))) ≤
      ∑ s∈(Finset.univ : Finset (Finset T)).filter (fun s => (m0 s : ℝ)≤R ^ 2),
        ((Fintype.card (Finset ι × Finset ι) : ℝ) ^ s.card)*E (W*m0 s):=by
  classical
  let P : ((T→Finset ι) × (T→Finset ι))→Finset T :=
    fun de => m9 de.1 ∪ m9 de.2
  let Z:=(Finset.univ : Finset (Finset T)).filter (fun s => (m0 s : ℝ)≤R ^ 2)
  have hmap : ∀ de∈S ×ˢ S,P de∈Z:=by
    intro de hde
    obtain ⟨hd,he⟩:=Finset.mem_product.mp hde
    have hna:=z6 (α:=ℝ) (m0 (m9 de.2))
    have hR : 0≤R:=hna.trans (hS _ he)
    refine z8.mpr ⟨Finset.mem_univ _,?_⟩
    have hu:=(Nat.cast_le.mpr (m0Q hT _ _) :
      ((m0 (P de) : ℕ) : ℝ) ≤
        ↑(m0 (m9 de.1)*m0 (m9 de.2)))
    rw [Nat.cast_mul] at hu
    exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
  simp only [mo,m1B]
  change (∑ de∈S ×ˢ S,E (W*m0 (P de)))≤_
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*m0 s))]
  refine z5 (fun s _ => ?_)
  let F:=(S ×ˢ S).filter (fun de => P de=s)
  change (∑ _de∈F,E (W*m0 s))≤_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply z1 _ (hE _)
  have hinj : Function.Injective (fun de : F =>
      fun p : s => ((de.val.1 p,de.val.2 p) : Finset ι × Finset ι)):=by
    intro de de' h
    apply Subtype.ext
    have hs : P de.val=s:=(z8.mp de.2).2
    have hs' : P de'.val=s:=(z8.mp de'.2).2
    have hzero (de : (T→Finset ι) × (T→Finset ι)) (he : P de=s) {p : T}
        (hp : p ∉ s) : de.1 p = ∅ ∧ de.2 p = ∅ := by
      have hh : p ∉ P de:=he.symm ▸ hp
      constructor
      · by_contra hd
        exact hh (Finset.mem_union_left _ (z8.mpr ⟨Finset.mem_univ _,hd⟩))
      · by_contra hd
        exact hh (Finset.mem_union_right _ (z8.mpr ⟨Finset.mem_univ _,hd⟩))
    have hpt (p : T) : (de.val.1 p,de.val.2 p)=(de'.val.1 p,de'.val.2 p):=by
      by_cases hp : p∈s
      · exact congrFun h ⟨p,hp⟩
      · obtain ⟨h₁,h₂⟩:=hzero _ hs hp
        obtain ⟨h₃,h₄⟩:=hzero _ hs' hp
        rw [h₁,h₂,h₃,h₄]
    exact Prod.ext (funext (fun p => congrArg Prod.fst (hpt p)))
      (funext (fun p => congrArg Prod.snd (hpt p)))
  have hcard:=Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at hcard
  exact_mod_cast hcard
lemma m1h {T : Finset ℕ} (hp : ∀ p∈T,p.Prime) :
    Function.Injective (m0 (T:=T)):=by
  let e : T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
  have hprime (s : Finset T) : ∀ p∈s.map e,p.Prime:=by
    intro p pp
    obtain ⟨p,_,rfl⟩:=Finset.mem_map.mp pp
    exact hp p p.2
  have he (s : Finset T) : (m0 s).primeFactors=s.map e:=by
    rw [show m0 s = ∏ p ∈ s.map e, p by rw [Finset.prod_map]; rfl,
      Nat.primeFactors_prod (hprime s)]
  intro s t h
  apply Finset.map_injective e
  rw [← he,← he,h]
lemma m1s {W : ℕ} {T : Finset ℕ}
    (hW : 0<W) (hp : ∀ p∈T,p.Prime) (hndvd : ∀ p∈T,¬ p ∣ W)
    (K : ℕ) (Z : Finset (Finset T)) :
    (∑ s∈Z,((K : ℝ) ^ s.card) ^ 2 / ((W*m0 s).totient : ℝ)) ≤
      (1 / (W.totient : ℝ))*(∏ p : T,(1+m4 p)) ^ (K ^ 2):=by
  let w : T→ℝ:=fun p => m4 p
  let z : T→ℝ:=fun p => (K : ℝ) ^ 2*w p
  have hφ : (0 : ℝ)<W.totient:=Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)
  have hw : ∀ p : T,0≤w p:=fun p => my (hp p p.2)
  have he (s : Finset T) : ((K : ℝ) ^ s.card) ^ 2 / ((W*m0 s).totient : ℝ) =
      (1 / (W.totient : ℝ))*∏ p∈s,z p:=by
    rw [m0v hp hndvd,Nat.cast_mul,Nat.cast_prod]
    have hprod : (∏ p∈s,(((p : ℕ) - 1 : ℕ) : ℝ))=(∏ p∈s,(((p : ℕ) : ℝ) - 1)):=by
      refine Finset.prod_congr (rfl : s=s) (fun (p : T) _ => ?_)
      rw [Nat.cast_sub (hp p p.2).one_le,Nat.cast_one]
    rw [hprod]
    unfold z w m4
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_inv_distrib,
      ← pow_mul,mul_comm s.card 2,pow_mul,div_eq_mul_inv,mul_inv,one_div]
    ring
  simp_rw [he,← Finset.mul_sum]
  apply z0 _ (one_div_nonneg.mpr hφ.le)
  calc
    _≤∑ s : Finset T,∏ p∈s,z p :=
      z2 (Finset.subset_univ _)
        (fun s _ _ => Finset.prod_nonneg (fun p _ => mul_nonneg (sq_nonneg _) (hw p)))
    _=∏ p : T,(1+z p):=by
      simpa only [Finset.powerset_univ] using (Finset.prod_one_add (f:=z) Finset.univ).symm
    _≤_:=by
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod (fun p _ => add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hw p))) (fun p _ => ?_)
      have h := one_add_mul_le_pow (a := w p) (show -2 ≤ w p by linarith [hw p]) (K ^ 2)
      simpa [z,Nat.cast_pow] using h
lemma m0l {α : Type*} (S : Finset α)
    (q : α→ℕ) (hq : Set.InjOn q S) (w : α→ℝ) {x : ℝ} (hx : 2≤x) {Q : ℕ}
    (hQ : (Q : ℝ)≤x) (hmap : ∀ s∈S,q s∈Finset.Icc 1 Q) :
    (∑ s∈S,w s*m1 x (q s)) ^ 2 ≤
      (∑ q∈Finset.Icc 1 Q,m1 x q)*((2*Real.log x+1)*x) *
      ∑ s∈S,(w s) ^ 2 / ((q s).totient : ℝ):=by
  classical
  let E:=m1 x
  have hE : ∀ j,0≤E j:=me x
  have hs : ∑ s∈S,E (q s)≤∑ j∈Finset.Icc 1 Q,E j:=by
    rw [← Finset.sum_image hq]
    exact z2
      (fun j hj => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj; exact hmap s hs)
      (fun j _ _ => hE j)
  have hg : ∑ s∈S,(w s) ^ 2*E (q s) ≤
      ((2*Real.log x+1)*x)*∑ s∈S,(w s) ^ 2 / ((q s).totient : ℝ):=by
    rw [Finset.mul_sum]
    refine z5 (fun s hs => ?_)
    obtain ⟨hl,hu⟩:=z9.mp (hmap s hs)
    have h:=m0d hx hl ((Nat.cast_le.mpr hu).trans hQ)
    exact (z0 h (sq_nonneg _)).trans_eq (by ring)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc
    _≤(∑ s∈S,E (q s))*∑ s∈S,(w s) ^ 2*E (q s):=by
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _ => hE (q s))
        (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))) (fun s _ => by ring_nf; exact le_rfl)
    _≤_:=by
      rw [mul_assoc]
      exact mul_le_mul hs hg (zf (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))))
        (zf (fun j _ => hE j))
lemma m29 {x z C D l A B : ℝ} {d j : ℕ}
    (hx : 0≤x) (hl : 1≤l) (hC : 0≤C) (hD : 0≤D)
    (hA : 0≤A) (hB : 0≤B)
    (ha : A≤C*x / l ^ (d+2*j+1)) (hb : B≤D*l ^ d)
    (hz : z ^ 2≤A*((2*l+1)*x)*B) :
    z≤Real.sqrt (3*C*D)*(x / l ^ j):=by
  have hl₀ : 0 < l := by linarith
  have hcl : 0 ≤ C * x / l ^ (d + 2 * j + 1) := div_nonneg (mul_nonneg hC hx) (by positivity)
  have hdl : 0≤D*l ^ d:=mul_nonneg hD (pow_nonneg hl₀.le _)
  have hm : (2 * l + 1) * x ≤ 3 * l * x := z1 (by linarith) hx
  have hbound : z ^ 2≤(C*x / l ^ (d+2*j+1))*(3*l*x)*(D*l ^ d):=by
    apply hz.trans
    exact mul_le_mul (mul_le_mul ha hm (by positivity) hcl) hb hB
      (mul_nonneg hcl (by positivity))
  have he : (C*x / l ^ (d+2*j+1))*(3*l*x)*(D*l ^ d) =
      (3*C*D)*(x / l ^ j) ^ 2:=by
    have hlp : l ^ (2 * j) = (l ^ j) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
    rw [pow_add,pow_add,hlp,pow_one,div_pow]
    field_simp
  rw [he] at hbound
  have hnn : 0 ≤ 3 * C * D := by positivity
  have hright : 0 ≤ Real.sqrt (3 * C * D) * (x / l ^ j) := by positivity
  apply le_of_abs_le
  rw [← abs_of_nonneg hright,← sq_le_sq]
  rw [mul_pow,Real.sq_sqrt hnn]
  exact hbound
lemma m12 (hbv : HasBombieriVinogradov) (d j : ℕ) :
    ∃ B C : ℝ,0≤C∧∀ {α : Type} (S : Finset α) (q : α→ℕ) (w : α→ℝ)
      {t D : ℝ} {Q : ℕ},2≤t→1≤Real.log t→(Q : ℝ)≤t →
      Q≤⌊Real.sqrt t / Real.log t ^ B⌋₊ →
      Set.InjOn q S→(∀ s∈S,q s∈Finset.Icc 1 Q)→0≤D →
      (∑ s∈S,(w s) ^ 2 / ((q s).totient : ℝ))≤D*(Real.log t) ^ d →
      ∑ s∈S,w s*m1 t (q s) ≤
        Real.sqrt (3*C*D)*(t / (Real.log t) ^ j):=by
  have hA : (0 : ℝ) < ((d + 2 * j + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨B,C,h⟩:=m1m (hbv:=hbv) hA
  refine ⟨B,max C 0,le_max_right _ _,?_⟩
  intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
  have ha:=h t ht Q hQ
  rw [Real.rpow_natCast] at ha
  have ham : ∑ q∈Finset.Icc 1 Q,m1 _ q ≤
      max C 0*t / (Real.log t) ^ (d+2*j+1):=ha.trans
    (zd (z1 (le_max_left _ _) (by linarith)) (by positivity))
  exact m29 (show 0 ≤ t by linarith) hlog (le_max_right _ _) hD
    (zf (fun _ _ => me _ _))
    (zf (fun s _ => div_nonneg (sq_nonneg _) (z6 _)))
    ham htot (m0l S q hinj w ht hQt hmap)
noncomputable def mt {α : Type*} [Fintype α] (c : α→ℝ) : ℝ :=
  1+∑ a : α,|c a|
lemma mX {α : Type*} [Fintype α] (c : α→ℝ) :
    0<mt c:=by
  unfold mt
  linarith [zf (s:=(Finset.univ : Finset α)) (fun a _ => abs_nonneg (c a))]
lemma m0t {α : Type*} [Fintype α] (c : α→ℝ) (a : α) :
    |c a|≤mt c :=
  (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) (Finset.mem_univ a)).trans
    (by unfold mt; linarith)
noncomputable def mi (W : ℕ) (R : ℝ) : ℝ :=
  ∏ p∈m2 W R,(1+m4 p)
lemma mL (W : ℕ) (R : ℝ) : 1≤mi W R :=
  Finset.one_le_prod (fun p hp => by linarith [my (mf hp)])
lemma mW (W : ℕ) (R : ℝ) :
    (∏ p : m2 W R,(1+m4 p))=mi W R :=
  (Finset.prod_subtype (m2 W R) (fun _ => Iff.rfl) (fun p => 1+m4 p)).symm
lemma mU {W : ℕ} (hW : 0<W) :
    ∃ A : ℝ,0<A∧∀ R : ℝ,2≤R→mi W R≤A*Real.log R:=by
  obtain ⟨C,hC⟩:=m0u hW
  let ρ:=(W.totient : ℝ) / W
  have hρ : 0 ≤ ρ := by positivity
  let A:=8*ρ+max C 0 / Real.log 2+1
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A, by dsimp [A]; positivity, fun R hR => ?_⟩
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hc : max C 0≤max C 0 / Real.log 2*Real.log R:=by
    calc
      _=max C 0 / Real.log 2*Real.log 2:=(div_mul_cancel₀ _ hl₂.ne').symm
      _ ≤ _ := z0 (Real.log_le_log (by norm_num) hR)
        (div_nonneg (le_max_right _ _) hl₂.le)
  have hh : mi W R≤8*ρ*Real.log R+C:=hC R hR
  dsimp [A]
  linarith [le_max_left C 0]
lemma m0o {W L : ℕ} (hW : 0<W) (hL : 0<L) :
    ∀ᶠ R : ℝ in atTop,mi W R≤(9*(L : ℝ))*mF W L R:=by
  obtain ⟨C,hC⟩:=m0u hW
  have hg:=(m06 (L:=1) hW Nat.one_pos).eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (2 : ℝ), hg] with R hR hc
  have hmain : mi W R≤8*((W.totient : ℝ) / W)*Real.log R+C:=hC R hR
  simp only [mF,Nat.cast_one,div_one] at hc
  have hl : (L : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hL.ne'
  have he : 9*(L : ℝ)*mF W L R=9*((W.totient : ℝ) / W)*Real.log R:=by
    unfold mF
    calc
      _ = 9 * ((((W.totient : ℝ) / W) * Real.log R / L) * L) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hl]; ring
  rw [he]
  linarith only [hc,hmain]
lemma m1L {a b A U K C ε : ℝ} {n : ℕ}
    (hU : 0<U) (hA : 0≤A) (hK : 0≤K) (hC : 0≤C) (hε : 0≤ε)
    (h : |a - b|≤C*A ^ n*ε) (hAK : A≤K*U) :
    |a / U ^ n - b / U ^ n|≤C*K ^ n*ε:=by
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hU _),div_le_iff₀ (pow_pos hU _)]
  calc
    _≤C*A ^ n*ε:=h
    _≤C*(K*U) ^ n*ε :=
      z1 (z0 (pow_le_pow_left₀ hA hAK _) hC) hε
    _ = _ := by rw [mul_pow]; ring
lemma m0C {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ℕ} (hL : 0<L) (c : (ι→Fin L)→ℝ) {ε : ℝ} (hε : 0<ε) :
    ∃ D : ℕ,2≤D∧∀ W : ℕ,0<W→(∀ p≤D,p.Prime→p ∣ W) →
      ∀ᶠ R : ℝ in atTop,∀ m : Option ι,
        |ms W R (md R c) m / mF W L R ^ mB m -
          m3 c m (fun _ => 1)|≤ε:=by
  classical
  let C:=mt c
  let K : ℝ:=8*Fintype.card (Finset ι × Finset ι)
  let B : ℝ:=C ^ 2*(9*(L : ℝ)) ^ (Fintype.card ι+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht : Tendsto (fun D : ℕ => K / (D : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop K
  have ht' : Tendsto (fun D : ℕ => B*(Real.exp (K / (D : ℝ)) - 1)) atTop (𝓝 0):=by
    have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
    simpa only [Function.comp_def,sub_self,mul_zero] using (he.sub (tendsto_const_nhds (x:=(1 : ℝ)))).const_mul B
  obtain ⟨D,hD,hsmall⟩:=((eventually_ge_atTop (2 : ℕ)).and
    (ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith)))).exists
  refine ⟨D,hD,fun W hW hWD => ?_⟩
  apply eventually_all.mpr
  intro m
  let n:=mB m
  let U:=mF W L
  let Tail:=Real.exp (K / (D : ℝ)) - 1
  have hTail : 0 ≤ Tail := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
  have hK : (1 : ℝ)≤9*(L : ℝ):=by
    have hh : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hn : n ≤ Fintype.card ι + 1 := by cases m <;> simp [n, mB]
  have hlim:=m0Y hW c m
  have herr : ∀ᶠ R : ℝ in atTop,
      |m3 c m (fun j => mN W R j / U R) -
        m3 c m (fun _ => 1)|<ε / 2:=by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0 : ℝ) < ε / 2 by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ),m0o hW hL,herr]
    with R hR hA hlimR
  have hU : 0<U R:=m1J hW hL hR
  have hUn : 0<U R ^ n:=pow_pos hU _
  have hC : 0≤C:=(mX c).le
  let T:=m2 W R
  let v : (T→Finset ι × Finset ι)→ℝ:=fun z =>
    md R c (fun p => (z p).1)*md R c (fun p => (z p).2)
  have hv : ∀ z,|v z|≤C ^ 2:=by
    intro z
    dsimp only [v]
    rw [abs_mul,pow_two]
    exact mul_le_mul
      (m0b hR.le c hC (m0t c) _)
      (m0b hR.le c hC (m0t c) _) (abs_nonneg _) hC
  have h:=m0K hD hWD R m v (sq_nonneg C) hv
  have hd : (∑ z : T→Finset ι × Finset ι,v z *
      ∏ p : T,ml (m4 p) m (z p))=m3 c m (mN W R) :=
    m0F hR.le c m
  rw [hd] at h
  have hlhs : |ms W R (md R c) m -
      m3 c m (mN W R)|≤C ^ 2*mi W R ^ n*Tail:=h
  have hpoly : m3 c m (fun j => mN W R j / U R) =
      m3 c m (mN W R) / U R ^ n:=by
    have he : mN W R=fun j : Fin L => U R*(mN W R j / U R):=by
      funext j
      rw [mul_div_left_comm,div_self hU.ne',mul_one]
    have hm:=m1p c m (U R) (fun j => mN W R j / U R)
    rw [← he] at hm
    exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
  have hnorm:=m1L hU (le_trans zero_le_one (mL W R))
    (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
  rw [← hpoly] at hnorm
  have hnorm' : _≤B*Tail:=hnorm.trans
    (z1 (z0 (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
  have htri:=abs_sub_le
    (ms W R (md R c) m / U R ^ n)
    (m3 c m (fun j => mN W R j / U R))
    (m3 c m (fun _ => 1))
  exact htri.trans (by linarith only [hnorm', hlimR, hsmall])
noncomputable def ma (X : ℝ) : ℝ:=X ^ (1 / 8 : ℝ)
lemma m0m : Tendsto ma atTop atTop :=
  tendsto_rpow_atTop (by norm_num)
lemma m23 {X : ℝ} (hX : 0≤X) :
    ma X ^ (2 : ℕ)=X ^ (1 / 4 : ℝ):=by
  unfold ma
  rw [← Real.rpow_natCast,← Real.rpow_mul hX]
  norm_num
lemma mz :
    ∀ᶠ X : ℝ in atTop,2≤ma X∧ma X≤X / 2:=by
  have hlarge := (tendsto_rpow_atTop (y := 7 / 8) (by norm_num)).eventually_ge_atTop 2
  filter_upwards [m0m.eventually_ge_atTop 2,hlarge,eventually_ge_atTop (0 : ℝ)]
    with X hX hpow hX₀
  refine ⟨hX, (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩
  calc
    ma X*2≤X ^ (1 / 8 : ℝ)*X ^ (7 / 8 : ℝ) :=
      z0 hpow (by exact zero_le_two.trans hX)
    _ = X := by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num
lemma m0a (a : ℝ) {b c : ℝ} (hb : 0<b) (hc : 0<c) :
    ∀ᶠ t : ℝ in atTop,Real.log t ^ a≤c*t ^ b:=by
  have ht:=(isLittleO_log_rpow_rpow_atTop a hb).bound hc
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with t h ht₁
  have hn : 0≤Real.log t:=Real.log_nonneg ht₁
  simpa only [Real.norm_of_nonneg (zg hn _),
    Real.norm_of_nonneg (zg (zero_le_one.trans ht₁) _)] using h
lemma m0D {A B : ℝ} (hA : 0<A) :
    ∀ᶠ t : ℝ in atTop,
      A*t ^ (1 / 4 : ℝ)≤t∧A*t ^ (1 / 4 : ℝ)≤Real.sqrt t / Real.log t ^ B:=by
  have h₁ := (tendsto_rpow_atTop (y := 3 / 4) (by norm_num)).eventually_ge_atTop A
  have h₂ := m0a B (b := 1 / 4) (by norm_num) (inv_pos.mpr hA)
  filter_upwards [h₁, h₂, eventually_gt_atTop (1 : ℝ)] with t ht₁ ht₂ ht
  have ht₀ : 0 < t := by linarith
  have hpow : 0≤t ^ (1 / 4 : ℝ):=zg ht₀.le _
  constructor
  · calc
      A*t ^ (1 / 4 : ℝ)≤t ^ (3 / 4 : ℝ)*t ^ (1 / 4 : ℝ) :=
        z1 ht₁ hpow
      _ = t := by rw [← Real.rpow_add ht₀]; norm_num
  · rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos ht) _),Real.sqrt_eq_rpow]
    calc
      A*t ^ (1 / 4 : ℝ)*Real.log t ^ B ≤
          A*t ^ (1 / 4 : ℝ)*(A⁻¹*t ^ (1 / 4 : ℝ)) :=
        z0 ht₂ (mul_nonneg hA.le hpow)
      _=t ^ (1 / 4 : ℝ)*t ^ (1 / 4 : ℝ):=by
        rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',one_mul]
      _ = t ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add ht₀]; norm_num
lemma m1i {X t : ℝ} (hX : 0≤X) (ht : X / 2≤t) :
    ma X ^ (2 : ℕ)≤2*t ^ (1 / 4 : ℝ):=by
  have ht' : 0 ≤ t := by linarith
  rw [m23 hX]
  calc
    X ^ (1 / 4 : ℝ)≤(2*t) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hX (by linarith) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) ht'
    _≤_:=by
      refine z1 ?_ (zg ht' _)
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact z3 (by norm_num) (by norm_num)
lemma m1C {η : ℝ} (hη : 0<η) (c : ℕ) :
    Tendsto (fun X : ℝ => η*X+(c : ℝ)) atTop atTop :=
  (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds
lemma m1y {W : ℕ} (hW : 0<W) (B : ℝ) {η : ℝ}
    (hη : (1 / 2 : ℝ)≤η) (c : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      let t:=η*X+(c : ℝ)
      (⌊(W : ℝ)*ma X ^ (2 : ℕ)⌋₊ : ℝ)≤t ∧
      ⌊(W : ℝ)*ma X ^ (2 : ℕ)⌋₊ ≤ ⌊Real.sqrt t / Real.log t ^ B⌋₊ := by
  have hη' : 0 < η := by linarith
  have hW' : (0 : ℝ)<W:=Nat.cast_pos.mpr hW
  have h:=(m1C hη' c).eventually
    (m0D (B := B) (show 0 < 2 * (W : ℝ) by positivity))
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hQ hX
  let t:=η*X+(c : ℝ)
  have ht : X / 2≤t:=by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hη) hX,z6 (α:=ℝ) c]
  have hbound : (W : ℝ)*ma X ^ (2 : ℕ)≤(2*(W : ℝ))*t ^ (1 / 4 : ℝ):=by
    have hmul:=z0 (m1i hX ht) hW'.le
    simpa only [← mul_assoc,mul_comm (W : ℝ) 2] using hmul
  have hf : (⌊(W : ℝ)*ma X ^ (2 : ℕ)⌋₊ : ℝ)≤(W : ℝ)*ma X ^ (2 : ℕ) :=
    Nat.floor_le (by positivity)
  exact ⟨hf.trans (hbound.trans hQ.1),Nat.le_floor (hf.trans (hbound.trans hQ.2))⟩
noncomputable def m2a {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (W : ℕ) (R : ℝ) (c : (ι→Fin L)→ℝ) (h : ι→ℕ) : ℕ→ℝ :=
  mR h (m5 (fun p : m2 W R => (p : ℕ)) (md R c))
noncomputable def m2b (W ν : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter (fun n => n ≡ ν [MOD W])
noncomputable def mk {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (W ν : ℕ) (X : ℝ) (c : (ι→Fin L)→ℝ) (h : ι→ℕ) (m : Option ι) : ℝ :=
  ∑ n∈m2b W ν X,m2a W (ma X) c h n ^ 2*mm h m n
lemma m0R {ι : Type*} [Fintype ι] [DecidableEq ι] {L W ν : ℕ}
    (hW : 0<W) (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W) {X : ℝ}
    (hX : 0≤X) (hR : 1≤ma X) (hRX : ma X≤X / 2)
    (hsep : ∀ p,p.Prime→¬ p ∣ W→Function.Injective (fun i => h i % p))
    (c : (ι→Fin L)→ℝ) (m : Option ι) :
    let R:=ma X;
    let T:=m2 W R;
    let coeff:=m5 (fun p : T => (p : ℕ)) (md R c);
    let S : Finset (T→Finset ι):=Finset.univ.filter (fun d => coeff d ≠ 0);
    |mk W ν X c h m -
        ((X / 2) / m.elim (W : ℝ) (fun _ => (W.totient : ℝ))) *
        ms W R (md R c) m| ≤
      (mt c*mi W R ^ Fintype.card ι) ^ 2 *
        (∑ de∈S ×ˢ S,mC h m (X / 2) X (mo W (fun p => de.1 p ∪ de.2 p))):=by
  classical
  dsimp only
  let R:=ma X
  let T:=m2 W R
  let C:=mt c
  let A:=mi W R
  have hC:=(mX c).le
  have hA:=(mL W R).trans' zero_le_one
  have ha : ∀ d,|m5 (fun p : T => (p : ℕ)) (md R c) d|≤C*A ^ Fintype.card ι:=by
    intro d
    change _≤C*mi W R ^ Fintype.card ι
    rw [← mW W R]
    exact m1f (fun p hp => (mf hp).two_le)
      (md R c) hC (fun a => m0b hR c hC (m0t c) _) d
  have he := m11 hW h hcop (show 0 ≤ X / 2 by linarith)
    (show X / 2 ≤ X by linarith) hRX
    (fun p hp => hsep p (mf hp) (mG hp))
    (md R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
  dsimp only at he
  rw [show X - X / 2 = X / 2 by ring] at he
  exact he
lemma m0M {ι : Type*} [Fintype ι] [DecidableEq ι] {W ν L : ℕ}
    (hW : 0<W) (hL : 0<L) (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W)
    (hsep : ∀ p,p.Prime→¬ p ∣ W→Function.Injective (fun i => h i % p))
    (c : (ι→Fin L)→ℝ) (hc : ∀ a,L<∑ i,((a i).val+1)→c a=0) :
    ∀ᶠ X : ℝ in atTop,
      |mk W ν X c h none -
        (X / 2 / (W : ℝ)) *
        ms W (ma X) (md (ma X) c) none|≤X:=by
  classical
  obtain ⟨A₀,hA₀,hA⟩:=mU hW
  let k:=Fintype.card ι
  let C:=mt c
  let K:=2*C ^ 2*A₀ ^ (4*k)
  have hK : 0<K:=by
    have hC : 0<C:=mX c
    dsimp [K]
    positivity
  have hlog := m0a (↑(4 * k : ℕ)) (b := 1 / 2) (by norm_num) (inv_pos.mpr hK)
  filter_upwards [mz, eventually_ge_atTop (1 : ℝ), hlog] with X hgeom hX hlogX
  let R:=ma X
  let A:=mi W R
  let T:=m2 W R
  let coeff:=m5 (fun p : T => (p : ℕ)) (md R c)
  let S : Finset (T→Finset ι):=Finset.univ.filter (fun d => coeff d ≠ 0)
  have hR1 : 1≤R:=one_le_two.trans hgeom.1
  have hR0 : 0≤R:=zero_le_one.trans hR1
  have hA' : 0≤A:=zero_le_one.trans (mL W R)
  have hp : ∀ p∈T,Nat.Prime p:=fun p hp => mf hp
  have hcount:=m1q (T:=T) (fun p hp' => (hp p hp').two_le) hR0 S
    (fun d hd => m0e (fun p hp' => (hp p hp').pos)
      (md R c) R (fun _ hr => m0B (fun p hp' => (hp p hp').pos)
        hL hR1 c hc hr) (z8.mp hd).2)
  rw [mW] at hcount
  have herror:=m0R hW h hcop (zero_le_one.trans hX) hR1 hgeom.2 hsep c none
  dsimp only at herror
  have hsum : (∑ de∈S ×ˢ S,mC h none (X / 2) X
      (mo W (fun p => de.1 p ∪ de.2 p)))=2*(S.card : ℝ) ^ 2:=by
    simp only [mC,Option.elim_none,Finset.sum_const,nsmul_eq_mul,
      Finset.card_product,Nat.cast_mul]
    ring
  have h₁:=herror.trans (show (C*A ^ k) ^ 2 *
      (∑ de∈S ×ˢ S,mC h none (X / 2) X
        (mo W (fun p => de.1 p ∪ de.2 p))) ≤
      2*C ^ 2*R ^ 2*A ^ (4*k) by
      rw [hsum]
      calc
        _≤(C*A ^ k) ^ 2*(2*(R*A ^ k) ^ 2) :=
          z0 (z0
            (pow_le_pow_left₀ (z6 _) hcount 2) (by norm_num)) (sq_nonneg _)
        _ = _ := by rw [pow_mul]; ring)
  have hlogR : Real.log R ≤ Real.log X := Real.log_le_log (by linarith) (by linarith only [hgeom.2, hX])
  have hAx : A≤A₀*Real.log X:=(hA R hgeom.1).trans (z0 hlogR hA₀.le)
  rw [Real.rpow_natCast] at hlogX
  apply h₁.trans
  calc
    _≤2*C ^ 2*R ^ 2*(A₀*Real.log X) ^ (4*k) :=
      z0 (pow_le_pow_left₀ hA' hAx _) (by positivity)
    _ = K * (R ^ 2 * Real.log X ^ (4 * k)) := by unfold K; rw [mul_pow]; ring
    _≤K*(R ^ 2*(K⁻¹*X ^ (1 / 2 : ℝ))):=by
      exact z0 (z0 hlogX (sq_nonneg _)) hK.le
    _=X ^ (3 / 4 : ℝ):=by
      rw [show R ^ 2 = X ^ (1 / 4 : ℝ) from m23 (by linarith)]
      calc
        _ = (K * K⁻¹) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hK.ne', one_mul, ← Real.rpow_add (by linarith)]; norm_num
    _ ≤ X := (z3 hX (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
lemma m1b {C A D t l : ℝ} (hl : 0<l) (k : ℕ) :
    (C*(A*l) ^ k) ^ 2*(D*(t / l ^ (2*k+2))) =
      ((C*A ^ k) ^ 2*D)*(t / l ^ 2):=by
  have he : l ^ (2 * k) = (l ^ k) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
  rw [mul_pow,pow_add,he]
  field_simp
  ring
lemma m1t {X t l K : ℝ} (hX : 0≤X) (ht : 0≤t) (htX : t≤2*X)
    (hl : 1≤l) (hK : 0≤K) (hKl : 4*K≤l) : K*(t / l ^ 2)≤X / 2:=by
  have hl₀ : 0 < l := by linarith
  have hl' : l ≤ l ^ 2 := by nlinarith [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl₀)]
  have h₁:=z0 htX hK
  have h₂ := z1 (hKl.trans hl') (show 0 ≤ X / 2 by linarith)
  nlinarith only [h₁,h₂]
lemma mV {ι : Type*} [Fintype ι] [DecidableEq ι] {W L : ℕ}
    (hW : 0<W) (hbv : HasBombieriVinogradov) (c : (ι→Fin L)→ℝ)
    {η : ℝ} (hη₀ : (1 / 2 : ℝ)≤η) (hη₁ : η≤1) (v : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      let R:=ma X;
      let t:=η*X+(v : ℝ);
      (mt c*mi W R ^ Fintype.card ι) ^ 2 *
        (∑ s∈(Finset.univ : Finset (Finset (m2 W R))).filter
          (fun s => (m0 s : ℝ)≤R ^ 2),
          (Fintype.card (Finset ι × Finset ι) : ℝ) ^ s.card *
          m1 t (W*m0 s))≤X / 2:=by
  classical
  let k:=Fintype.card ι
  let K:=Fintype.card (Finset ι × Finset ι)
  let j:=2*k+2
  let d:=K ^ 2
  let C:=mt c
  have hC : 0≤C:=(mX c).le
  obtain ⟨A₀,hA₀,hEuler⟩:=mU hW
  obtain ⟨B,Cbv,hCbv,hbound⟩:=m12 hbv d j
  let D:=(1 / (W.totient : ℝ))*A₀ ^ d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let N:=Real.sqrt (3*Cbv*D)
  let Tail:=(C*A₀ ^ k) ^ 2*N
  have hTail : 0 ≤ Tail := by dsimp [Tail, N]; positivity
  have hη : 0 < η := by linarith
  have ht:=m1C hη v
  have hlog:=Real.tendsto_log_atTop.comp ht
  filter_upwards [mz,eventually_ge_atTop ((v : ℝ)+1),
    m1y hW B hη₀ v,ht.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4 * Tail)] with X hgeom hX hcut ht₂ hlog₁ hlogTail
  dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail
  dsimp only
  let R:=ma X
  let T:=m2 W R
  let A:=mi W R
  let t : ℝ:=η*X+v
  let Z:=(Finset.univ : Finset (Finset T)).filter (fun s => (m0 s : ℝ)≤R ^ 2)
  let Q:=⌊(W : ℝ)*R ^ (2 : ℕ)⌋₊
  let q : Finset T→ℕ:=fun s => W*m0 s
  let w : Finset T→ℝ:=fun s => (K : ℝ) ^ s.card
  have hX₀ : 0 ≤ X := by linarith [z6 (α := ℝ) v]
  have ht₀ : 0 ≤ t := by linarith only [ht₂]
  have htX : t≤2*X:=by
    dsimp only [t]
    have hmul:=z1 hη₁ hX₀
    linarith only [hmul,hX]
  have hRt : R≤t:=hgeom.2.trans (by
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀,z6 (α:=ℝ) v])
  have hA : 0≤A:=zero_le_one.trans (mL W R)
  have hAbound : A≤A₀*Real.log t:=(hEuler R hgeom.1).trans
    (z0 (Real.log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
  have hp : ∀ p∈T,p.Prime:=fun p hp => mf hp
  have hnot : ∀ p∈T,¬ p ∣ W:=fun p hp => mG hp
  have hinj : Function.Injective q:=fun s t he =>
    m1h hp (Nat.eq_of_mul_eq_mul_left hW he)
  have hmap : ∀ s∈Z,q s∈Finset.Icc 1 Q:=by
    intro s hs
    have hp₀ : 0<m0 s:=Finset.prod_pos (fun p _ => (hp p p.2).pos)
    refine z9.mpr ⟨Nat.mul_pos hW hp₀,Nat.le_floor ?_⟩
    change (↑(W*m0 s) : ℝ)≤_
    rw [Nat.cast_mul]
    exact z0 (z8.mp hs).2 (z6 W)
  have htot:=m1s hW hp hnot K Z
  rw [mW] at htot
  have htotal : ∑ s∈Z,(w s) ^ 2 / ((q s).totient : ℝ)≤D*Real.log t ^ d :=
    htot.trans (by
      calc
        _≤(1 / (W.totient : ℝ))*(A₀*Real.log t) ^ d :=
          z0 (pow_le_pow_left₀ hA hAbound _) (by positivity)
        _ = _ := by dsimp [D]; rw [mul_pow]; ring)
  have hBV : ∑ s∈Z,w s*m1 t (q s)≤N*(t / (Real.log t) ^ j) :=
    hbound Z q w ht₂ hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
  have hE : 0≤∑ s∈Z,w s*m1 t (q s) :=
    zf (fun s _ => mul_nonneg (pow_nonneg (z6 K) _) (me _ _))
  have hcoef : (C*A ^ k) ^ 2≤(C*(A₀*Real.log t) ^ k) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
      (z0 (pow_le_pow_left₀ hA hAbound _) hC) 2
  change (C*A ^ k) ^ 2*(∑ s∈Z,w s*m1 t (q s))≤X / 2
  calc
    _≤(C*(A₀*Real.log t) ^ k) ^ 2*(N*(t / (Real.log t) ^ j)) :=
      mul_le_mul hcoef hBV hE (sq_nonneg _)
    _ = Tail * (t / Real.log t ^ 2) := m1b (by linarith) k
    _≤_:=m1t hX₀ ht₀ htX hlog₁ hTail hlogTail
lemma m0N {ι : Type*} [Fintype ι] [DecidableEq ι] {W ν L : ℕ}
    (hW : 0<W) (hL : 0<L) (hbv : HasBombieriVinogradov)
    (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W)
    (hsep : ∀ p,p.Prime→¬ p ∣ W→Function.Injective (fun i => h i % p))
    (c : (ι→Fin L)→ℝ) (hc : ∀ a,L<∑ i,((a i).val+1)→c a=0) (m : ι) :
    ∀ᶠ X : ℝ in atTop,
      |mk W ν X c h (some m) -
        (X / 2 / (W.totient : ℝ)) *
        ms W (ma X) (md (ma X) c) (some m)|≤X:=by
  classical
  have he₁ := mV hW hbv c (η := 1) (by norm_num) le_rfl (h m)
  have he₂ := mV hW hbv c (η := 1 / 2) le_rfl (by norm_num) (h m)
  filter_upwards [mz,eventually_ge_atTop (0 : ℝ),he₁,he₂]
    with X hgeom hX he₁ he₂
  dsimp only at he₁ he₂
  let R:=ma X
  let T:=m2 W R
  let coeff:=m5 (fun p : T => (p : ℕ)) (md R c)
  let S : Finset (T→Finset ι):=Finset.univ.filter (fun d => coeff d ≠ 0)
  let F:=(mt c*mi W R ^ Fintype.card ι) ^ 2
  have hR1 : 1≤R:=one_le_two.trans hgeom.1
  have hp : ∀ p∈T,Nat.Prime p:=fun p hp => mf hp
  have hs : ∀ d∈S,(m0 (m9 d) : ℝ)≤R:=fun d hd =>
    (m0e (fun p hp' => (hp p hp').pos)
      (md R c) R (fun _ hr => m0B (fun p hp' => (hp p hp').pos)
        hL hR1 c hc hr) (z8.mp hd).2).2
  have hs₁:=m09 (fun p hp' => (hp p hp').pos) S W hs
    (m1 (X+h m)) (me _)
  have hs₂:=m09 (fun p hp' => (hp p hp').pos) S W hs
    (m1 (X / 2+h m)) (me _)
  have herror:=m0R hW h hcop hX hR1 hgeom.2 hsep c (some m)
  dsimp only at herror
  refine herror.trans ?_
  change F*(∑ de∈S ×ˢ S,
    (m1 (X+h m) (mo W (fun p => de.1 p ∪ de.2 p)) +
    m1 (X / 2+h m) (mo W (fun p => de.1 p ∪ de.2 p))))≤X
  rw [Finset.sum_add_distrib,mul_add]
  rw [one_mul] at he₁
  rw [show (1 / 2 : ℝ) * X = X / 2 by ring] at he₂
  have hF : 0≤F:=sq_nonneg _
  have hb₁:=(z0 hs₁ hF).trans he₁
  have hb₂:=(z0 hs₂ hF).trans he₂
  linarith only [hb₁,hb₂]
noncomputable def mD {ι : Type*} [Fintype ι] (W L : ℕ) (X : ℝ)
    (m : Option ι) : ℝ :=
  (X / 2 / m.elim (W : ℝ) (fun _ => (W.totient : ℝ))) *
    mF W L (ma X) ^ mB m
lemma m1M {ι : Type*} [Fintype ι] {W L : ℕ}
    (hW : 0<W) (hL : 0<L) {X : ℝ} (hX : 0<X) (m : ι) :
    mD W L X (some m) =
    mD W L X (none : Option ι)*(Real.log X / (8*(L : ℝ))):=by
  have hW' : (W : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hW.ne'
  have hφ : (W.totient : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hW).ne'
  have hL' : (L : ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hL.ne'
  simp only [mD,mB,Option.elim_some,Option.elim_none,Nat.add_zero,pow_succ]
  have he : mF W L (ma X) =
      ((W.totient : ℝ) / W)*(Real.log X / (8*(L : ℝ))):=by
    unfold mF ma
    rw [Real.log_rpow hX]
    field_simp
  rw [he]
  field_simp
lemma m1j {e X α U a b c : ℝ} {d : ℕ}
    (hα : 0≤α) (hU : 0<U) (hX : X≤e*(α*U ^ d))
    (hab : |a - α*b|≤X) (hbc : |b / U ^ d - c|≤e) :
    (c - 2*e)*(α*U ^ d)≤a∧a≤(c+2*e)*(α*U ^ d):=by
  have hU' : 0<U ^ d:=pow_pos hU _
  obtain ⟨hl,hu⟩:=abs_le.mp hbc
  have hlo : (c - e) * U ^ d ≤ b := (le_div_iff₀ hU').mp (by linarith)
  have hhi : b ≤ (c + e) * U ^ d := (div_le_iff₀ hU').mp (by linarith)
  have hlo':=z0 hlo hα
  have hhi':=z0 hhi hα
  obtain ⟨hal,hau⟩:=abs_le.mp hab
  constructor <;> nlinarith only [hlo',hhi',hal,hau,hX]
lemma m0H {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W ν L : ℕ} (hW : 0<W) (hL : 0<L) (hbv : HasBombieriVinogradov)
    (h : ι→ℕ) (hcop : ∀ i,(ν+h i).Coprime W)
    (hsep : ∀ p,p.Prime→¬ p ∣ W→Function.Injective (fun i => h i % p))
    (c : (ι→Fin L)→ℝ) (hc : ∀ a,L<∑ i,((a i).val+1)→c a=0) {ε : ℝ} (hε : 0<ε)
    (hmodel : ∀ᶠ R : ℝ in atTop,∀ m : Option ι,
      |ms W R (md R c) m / mF W L R ^ mB m -
        m3 c m (fun _ => 1)|≤ε) :
    ∀ᶠ X : ℝ in atTop,∀ m : Option ι,
      (m3 c m (fun _ => 1) - 2*ε)*mD W L X m
        ≤ mk W ν X c h m ∧
      mk W ν X c h m
        ≤ (m3 c m (fun _ => 1)+2*ε)*mD W L X m:=by
  let U : ℝ→ℝ:=fun X => mF W L (ma X)
  have hU:=(m06 hW hL).comp m0m
  have hobs : ∀ᶠ X : ℝ in atTop,∀ m : Option ι,
      |mk W ν X c h m -
        (X / 2 / m.elim (W : ℝ) (fun _ => (W.totient : ℝ))) *
          ms W (ma X) (md (ma X) c) m|≤X:=by
    apply eventually_all.mpr
    intro m
    cases m with
    | none => exact m0M hW hL h hcop hsep c hc
    | some m => exact m0N hW hL hbv h hcop hsep c hc m
  filter_upwards [eventually_gt_atTop (0 : ℝ),m0m.eventually hmodel,
    hU.eventually_ge_atTop (1 : ℝ),hU.eventually_ge_atTop (2*(W : ℝ) / ε),hobs]
    with X hX hb hU₁ hU₂ ha
  intro m
  let P:=m.elim (W : ℝ) (fun _ => (W.totient : ℝ))
  have hP : 0<P:=by
    cases m
    · exact Nat.cast_pos.mpr hW
    · exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hW)
  have hPW : P≤(W : ℝ):=by
    cases m
    · exact le_rfl
    · exact Nat.cast_le.mpr (Nat.totient_le W)
  have hdeg : 1≤mB m:=by
    have hk:=Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)
    unfold mB
    omega
  have hUpos : 0<U X:=lt_of_lt_of_le zero_lt_one hU₁
  have hpow : U X≤U X ^ mB m :=
    (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
  have hεpow : 2*P≤ε*U X ^ mB m:=by
    have h₁ : 2*(W : ℝ)≤U X*ε:=(div_le_iff₀ hε).mp hU₂
    have h₂:=z1 hpow hε.le
    have h₃ := z0 hPW (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h₁,h₂,h₃]
  have hα : 0≤X / 2 / P:=div_nonneg
    (div_nonneg hX.le (show (0 : ℝ) ≤ 2 by norm_num)) hP.le
  have hXs : X≤ε*(X / 2 / P*U X ^ mB m):=by
    have hh:=z0 hεpow hα
    have he : X / 2 / P*(2*P)=X:=by
      calc
        _ = (X / 2 * 2 / P) * P := by ring
        _=X / 2*2:=div_mul_cancel₀ _ hP.ne'
        _ = X := by ring
    rw [he] at hh
    exact hh.trans_eq (by ring)
  exact m1j hα hUpos hXs (ha m) (hb m)
lemma m1k {r I J L s ℓ b c : ℝ}
    (hr : 0≤r) (hI : 0<I) (hL : 0<L) (hs : 0<s) (hℓ : 0<ℓ)
    (hJ : 128*(r+1)*I<J / L) (hb : b≤2*I*s)
    (hc : (J / 2)*(s*(ℓ / (8*L)))≤c) :
    r*(2*ℓ)*b<c:=by
  have hfac : 0<s*ℓ:=mul_pos hs hℓ
  have hj : 4*r*I<(J / L) / 16:=by
    nlinarith only [hJ,hI,mul_nonneg hr hI.le]
  have hh:=mul_lt_mul_of_pos_right hj hfac
  have he : (J / L) / 16 * (s * ℓ) = (J / 2) * (s * (ℓ / (8 * L))) := by ring
  calc
    _≤(r*(2*ℓ))*(2*I*s) :=
      z0 hb (mul_nonneg hr (by positivity))
    _ = (4 * r * I) * (s * ℓ) := by ring
    _<(J / 2)*(s*(ℓ / (8*L))):=hh.trans_eq he
    _≤_:=hc
lemma m2e {k : ℕ} {I : ℝ} (hI : 0<I) :
    ∃ ε : ℝ,0<ε∧2*ε≤I∧(k : ℝ)*(2*ε)≤I / 2:=by
  have hk : (0 : ℝ)≤k:=z6 k
  let ε:=I / (4*((k : ℝ)+1))
  have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by linarith
  refine ⟨ε,div_pos hI hden,?_,?_⟩
  · change 2*(I / (4*((k : ℝ)+1)))≤I
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith [mul_nonneg hk hI.le]
  · change (k : ℝ)*(2*(I / (4*((k : ℝ)+1))))≤I / 2
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hden]
    ring_nf
    linarith
lemma maynard_affine_for_weight {r k L : ℕ} (hk : 0<k) (hL : 0<L)
    (c : (Fin k→Fin L)→ℝ)
    (hc : ∀ a,L<∑ i : Fin k,((a i).val+1)→c a=0)
    (hI : 0<∑ a : Fin k→Fin L,(c a) ^ 2)
    (hvar : 128*((r : ℝ)+1)*(∑ a : Fin k→Fin L,(c a) ^ 2) <
      (1 / (L : ℝ))*∑ m : Fin k,
        ∑ a∈(Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL⟩),
          (∑ j : Fin L,c (Function.update a m j)) ^ 2)
    (hbv : HasBombieriVinogradov) (h : Fin k→ℕ) (hinj : Function.Injective h)
    {M b : ℕ} (hM : 0<M)
    (hadm : ∀ p,p.Prime→∃ x,∀ i,¬ p ∣ M*x+b+h i) (N : ℕ) :
    ∃ x,N<x∧r≤((Finset.univ : Finset (Fin k)).filter
      (fun i => (M*x+b+h i).Prime)).card:=by
  classical
  letI : Nonempty (Fin k):=⟨⟨0,hk⟩⟩
  let I:=∑ a : Fin k→Fin L,(c a) ^ 2
  let Jm : Fin k→ℝ:=fun m => ∑ a ∈
    (Finset.univ : Finset (Fin k→Fin L)).filter (fun a => a m=⟨0,hL⟩),
    (∑ j : Fin L,c (Function.update a m j)) ^ 2
  let J:=∑ m : Fin k,Jm m
  have hIJ : 128*((r : ℝ)+1)*I<J / (L : ℝ):=by
    change _<(1 / (L : ℝ))*J at hvar
    rwa [one_div_mul_eq_div] at hvar
  have hL' : (0 : ℝ)<L:=Nat.cast_pos.mpr hL
  have hI' : 0<I:=hI
  have hr : (0 : ℝ)≤r:=z6 r
  have hI_J : I≤J:=by
    have h₁:=(lt_div_iff₀ hL').mp hIJ
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h₂ : (1 : ℝ)≤128*((r : ℝ)+1)*L:=by
      have h₃ := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 128 * ((r : ℝ) + 1) by linarith) hL1
      exact h₃
    have hh:=z1 h₂ hI'.le
    nlinarith only [h₁,hh]
  obtain ⟨ε,hε,hεI,hεJ⟩:=m2e (k:=k) hI'
  obtain ⟨D,_,hmodel⟩:=m0C hL c hε
  obtain ⟨W,ν,hW,hMW,_,hν,hWD,hcop,hsep⟩ :=
    m0y h hinj hM hadm D
  have he:=m0H hW hL hbv h hcop hsep c hc hε (hmodel W hW hWD)
  let B : ℕ:=Finset.univ.sup h
  have hB : ∀ i,h i≤B:=fun i => Finset.le_sup (f:=h) (Finset.mem_univ i)
  have hall : ∀ᶠ X : ℝ in atTop,
      (∀ m : Option (Fin k),
        (m3 c m (fun _ => 1) - 2*ε)*mD W L X m
          ≤ mk W ν X c h m ∧
        mk W ν X c h m
          ≤ (m3 c m (fun _ => 1)+2*ε)*mD W L X m) ∧
      2≤ma X∧2≤X∧(B : ℝ)≤X∧2*((M*N+b : ℕ) : ℝ)≤X:=by
    filter_upwards [he,mz,eventually_ge_atTop (2 : ℝ),
      eventually_ge_atTop (B : ℝ),eventually_ge_atTop (2*((M*N+b : ℕ) : ℝ))]
      with X hmom hR hX hBX hXN
    exact ⟨hmom,hR.1,hX,hBX,hXN⟩
  obtain ⟨X,hmom,hR,hX,hBX,hXN⟩:=hall.exists
  have hX₀ : 0 < X := by linarith
  have hℓ : 0 < Real.log X := Real.log_pos (by linarith)
  let s:=mD W L X (none : Option (Fin k))
  have hs : 0<s:=by
    unfold s mD
    simp only [Option.elim_none]
    exact mul_pos (div_pos (div_pos hX₀ (by norm_num)) (Nat.cast_pos.mpr hW))
      (pow_pos (m1J hW hL (by linarith)) _)
  let v:=s*(Real.log X / (8*(L : ℝ)))
  have hv : 0 ≤ v := mul_nonneg hs.le (div_nonneg hℓ.le (by positivity))
  have hs1 : mk W ν X c h none≤2*I*s:=by
    have hh:=(hmom (none : Option (Fin k))).2
    rw [m0Z] at hh
    exact hh.trans (z1 (by linarith only [hεI]) hs.le)
  have hpoint (m : Fin k) : (Jm m - 2*ε)*v≤mk W ν X c h (some m):=by
    have hh:=(hmom (some m)).1
    rw [m10 c m ⟨0,hL⟩,m1M hW hL hX₀] at hh
    exact hh
  have hs2 : (J / 2)*v≤∑ m : Fin k,mk W ν X c h (some m):=by
    have hh:=z5 (fun m (_ : m∈(Finset.univ : Finset (Fin k))) => hpoint m)
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact (z1
      (show J / 2 ≤ J - (k : ℝ) * (2 * ε) by linarith only [hI_J, hεJ]) hv).trans hh
  have hgap:=m1k hr hI' hL' hs hℓ hIJ hs1 hs2
  let S:=m2b W ν X
  let u:=m2a W (ma X) c h
  have hnone : mk W ν X c h none=∑ n∈S,u n ^ 2:=by
    simp only [mk,mm,Option.elim_none,mul_one,S,u]
  have hsome : (∑ m : Fin k,mk W ν X c h (some m)) =
      ∑ n∈S,u n ^ 2*∑ i : Fin k,m0z (n+h i):=by
    simp only [mk,mm,Option.elim_some,S,u]
    rw [Finset.sum_comm]
    exact z4 rfl (fun n _ => (Finset.mul_sum ..).symm)
  rw [hnone,hsome] at hgap
  have hlog : ∀ n∈S,∀ i,(n+h i).Prime→Real.log ((n+h i : ℕ) : ℝ)≤2*Real.log X:=by
    intro n hn i hp
    have hnX : (n : ℝ)≤X:=(Nat.cast_le.mpr (zb.mp (z8.mp hn).1).2).trans
      (Nat.floor_le hX₀.le)
    have hiX : (h i : ℝ)≤X:=(Nat.cast_le.mpr (hB i)).trans hBX
    have hsum : ((n+h i : ℕ) : ℝ)≤X ^ (2 : ℕ):=by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hX)]
    have hh:=Real.log_le_log (Nat.cast_pos.mpr hp.pos) hsum
    rw [Real.log_pow] at hh
    exact hh
  obtain ⟨n,hn,hrn⟩:=m0P r S (fun n i => n+h i) u
    (show 0 ≤ 2 * Real.log X by positivity) hlog hgap
  have hmod : n ≡ b [MOD M]:=((z8.mp hn).2.of_dvd hMW).trans hν
  have hbig : M*N+b<n:=by
    have hlt := (Nat.floor_lt (show 0 ≤ X / 2 by positivity)).mp
      (zb.mp (z8.mp hn).1).1
    exact_mod_cast (show ((M * N + b : ℕ) : ℝ) < n by linarith)
  obtain ⟨x,hx,rfl⟩:=m1A hbig hmod
  exact ⟨x,hx,hrn⟩
section BridgeAndGlue
open Finset Real
open scoped BigOperators ArithmeticFunction.vonMangoldt

theorem maynard_tao (hbv : HasBombieriVinogradov) (r : ℕ) :
    ∃ k : ℕ, ∀ (H : Finset ℕ) (M b : ℕ), k ≤ H.card → 0 < M →
      (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a) →
      ∀ N : ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M * x + b + a).Prime).card := by
  classical
  obtain ⟨k, L, hk, hL, c, _, hc, hI, hvar⟩ :=
    exists_maynard_weights (128 * ((r : ℝ) + 1))
  refine ⟨k, fun H M b hcard hM hAdmissible N => ?_⟩
  obtain ⟨H', hsub, hcard'⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin k ≃ H' := (H'.equivFinOfCardEq hcard').symm
  let h : Fin k → ℕ := fun i => (e i : ℕ)
  have hinj : Function.Injective h := Subtype.val_injective.comp e.injective
  have hmem : ∀ i, h i ∈ H := fun i => hsub (e i).2
  have hadm : ∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M * x + b + h i := by
    intro p hp
    obtain ⟨x, hx⟩ := hAdmissible p hp
    exact ⟨x, fun i => hx (h i) (hmem i)⟩
  obtain ⟨x, hx, hr⟩ := maynard_affine_for_weight hk hL c hc hI hvar hbv h hinj hM hadm N
  let I := (Finset.univ : Finset (Fin k)).filter (fun i => (M * x + b + h i).Prime)
  let f : Fin k ↪ ℕ := ⟨h, hinj⟩
  have hmap : I.map f ⊆ H.filter (fun a => (M * x + b + a).Prime) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_filter.mpr ⟨hmem i, (Finset.mem_filter.mp hi).2⟩
  refine ⟨x, hx, hr.trans ?_⟩
  simpa only [Finset.card_map] using Finset.card_le_card hmap

lemma endpoint_le {x : ℝ} {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q c - x / q.totient| ≤
      (OAI.LargePrimeGaps.endpointError x q : ℝ) := by
  have h := Finset.le_sup (f := fun c => if Nat.Coprime c q then
    NNReal.mk (|OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q c -
      x / q.totient|) (abs_nonneg _) else 0) (Finset.mem_range.mpr hc)
  have hr := NNReal.coe_le_coe.mpr h
  simpa only [if_pos hcop, NNReal.coe_mk, OAI.LargePrimeGaps.endpointError] using hr

lemma psi_ap_sub_theta_ap_le {x : ℝ} (hx : 1 ≤ x) (q a : ℕ) :
    |thetaProgression x q a - OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q (a % q)| ≤
      2 * Real.sqrt x * Real.log x := by
  let S := (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = a % q)
  have htheta : thetaProgression x q a = ∑ p ∈ S.filter Nat.Prime, Λ p := by
    unfold thetaProgression
    refine Finset.sum_bij (fun p _ => p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hr, hpP, hmod⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpP.pos, ?_⟩, hmod⟩, hpP⟩
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    · intro _ _ _ _ h; exact h
    · intro p hp
      obtain ⟨hs, hpP⟩ := Finset.mem_filter.mp hp
      obtain ⟨hioc, hmod⟩ := Finset.mem_filter.mp hs
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpP, hmod⟩, rfl⟩
      exact Nat.lt_succ_of_le (Finset.mem_Ioc.mp hioc).2
    · intro p hp
      exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
  have hsplit : OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q (a % q) =
      (∑ n ∈ S.filter Nat.Prime, Λ n) + ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n := by
    unfold OAI.LargePrimeGaps.residuePrefix OAI.LargePrimeGaps.residueSlice
    exact (Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => Λ n)).symm
  have hdiff : OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q (a % q) - thetaProgression x q a =
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n := by
    rw [htheta, hsplit]; ring
  have hnn : 0 ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsub : S.filter (fun n => ¬ n.Prime) ⊆ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => ¬ n.Prime) := by
    intro n hn
    obtain ⟨hs, hnp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, hnp⟩
  have hle : ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_sub_comm, hdiff, abs_of_nonneg hnn]
  exact hle.trans (Chebyshev.psi_sub_theta_le hx)

lemma bounded_range {X A B : ℝ} (hX : 3 ≤ X) (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → x ≤ X → ∀ a : ℕ → ℕ,
      (∑ q ∈ Icc 1 ⌊Real.sqrt x / (Real.log x) ^ B⌋₊, progressionError x q (a q)) ≤
        C * x / (Real.log x) ^ A := by
  let K := ⌊Real.sqrt X / (Real.log 2) ^ B⌋₊
  let T := ((⌊X⌋₊ : ℝ) + 1) * X + X
  have Xp : 0 < X := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lX : 0 < Real.log X := Real.log_pos (by linarith)
  refine ⟨K * T * (Real.log X) ^ A, by positivity, ?_⟩
  intro x hx hxX a
  have xp : 0 < x := by linarith
  have lx : 0 < Real.log x := Real.log_pos (by linarith)
  have lp := Real.rpow_pos_of_pos lx A
  let Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have qK : Q ≤ K := Nat.floor_mono (div_le_div₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt hxX) (Real.rpow_pos_of_pos l2 B)
    (Real.rpow_le_rpow l2.le (Real.log_le_log (by norm_num) hx) hB))
  have each (q : ℕ) (hq : q ∈ Icc 1 Q) : progressionError x q (a q) ≤ T := by
    let S := (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ a q [MOD q])
    have hcard : S.card ≤ ⌊X⌋₊ + 1 :=
      (card_filter_le _ _).trans (by simpa using Nat.add_le_add_right (Nat.floor_mono hxX) 1)
    have su : (∑ p ∈ S, Real.log p) ≤ ((⌊X⌋₊ : ℝ) + 1) * X := by
      calc _ ≤ ∑ _p ∈ S, X := by
             apply sum_le_sum; intro p hp
             have pp := (mem_filter.mp hp).2.1
             have pn := mem_range.mp (mem_filter.mp hp).1
             have le : (p : ℝ) ≤ x :=
               (show (p : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast (show p ≤ ⌊x⌋₊ by omega)).trans (Nat.floor_le xp.le)
             exact (Real.log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
           _ ≤ _ := by
             rw [sum_const, nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) Xp.le
    have sl : 0 ≤ ∑ p ∈ S, Real.log p := sum_nonneg (fun p hp =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
    have tq : 1 ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hq).1
    have dv := div_le_self xp.le tq
    unfold progressionError thetaProgression
    dsimp only [T]
    rw [abs_le]
    constructor <;> nlinarith [div_nonneg xp.le (by positivity : (0 : ℝ) ≤ Nat.totient q),
      mul_nonneg (by positivity : 0 ≤ (⌊X⌋₊ : ℝ) + 1) Xp.le]
  have est : (∑ q ∈ Icc 1 Q, progressionError x q (a q)) ≤ K * T := by
    calc _ ≤ ∑ _q ∈ Icc 1 Q, T := sum_le_sum each
         _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]; gcongr
  apply (le_div_iff₀ lp).mpr
  calc _ ≤ K * T * (Real.log X) ^ A :=
         mul_le_mul est (Real.rpow_le_rpow lx.le (Real.log_le_log xp hxX) hA.le) lp.le (by positivity)
       _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

lemma hasBombieriVinogradov_of_oai (hoai : OAI.LargePrimeGaps.BombieriVinogradov) :
    HasBombieriVinogradov := by
  intro A hA
  obtain ⟨b, hb, M, hM, x₀, hx₀, hbv⟩ := hoai A hA
  let B : ℝ := max b (A + 1)
  have hB0 : 0 ≤ B := le_trans hb.le (le_max_left _ _)
  let X₀ : ℝ := max x₀ 3
  have hX₀3 : 3 ≤ X₀ := le_max_right _ _
  obtain ⟨C₀, hC₀, hsmall⟩ := bounded_range hX₀3 hA hB0
  refine ⟨B, C₀ + M + 2, fun x hx a ha => ?_⟩
  by_cases hlarge : X₀ ≤ x
  · have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hx_x0 : x₀ ≤ x := (le_max_left _ _).trans hlarge
    have hl1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) this
    have hl0 : 0 < Real.log x := by linarith
    let Q := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
    let Q' := ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-b)⌋₊
    have hQQ' : Q ≤ Q' := by
      apply Nat.floor_mono
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hl0.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_left b (A + 1))))
        (Real.rpow_nonneg hx0.le _)
    have hper : ∀ q ∈ Icc 1 Q, progressionError x q (a q) ≤
        2 * Real.sqrt x * Real.log x + (OAI.LargePrimeGaps.endpointError x q : ℝ) := by
      intro q hq
      have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
      have hc : a q % q < q := Nat.mod_lt _ hq1
      have hcop : Nat.Coprime (a q % q) q := by
        change Nat.gcd (a q % q) q = 1
        rw [← Nat.gcd_rec, Nat.gcd_comm]
        exact ha q
      unfold progressionError
      calc |thetaProgression x q (a q) - x / (q.totient : ℝ)|
          ≤ |thetaProgression x q (a q) - OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q (a q % q)| +
            |OAI.LargePrimeGaps.residuePrefix Λ ⌊x⌋₊ q (a q % q) - x / (q.totient : ℝ)| :=
              abs_sub_le _ _ _
        _ ≤ 2 * Real.sqrt x * Real.log x + (OAI.LargePrimeGaps.endpointError x q : ℝ) :=
              add_le_add (psi_ap_sub_theta_ap_le hx1 q (a q)) (endpoint_le hc hcop)
    have hsum1 : ∑ q ∈ Icc 1 Q, progressionError x q (a q) ≤
        (Q : ℝ) * (2 * Real.sqrt x * Real.log x) + ∑ q ∈ Icc 1 Q, (OAI.LargePrimeGaps.endpointError x q : ℝ) := by
      calc _ ≤ ∑ q ∈ Icc 1 Q, (2 * Real.sqrt x * Real.log x + (OAI.LargePrimeGaps.endpointError x q : ℝ)) :=
             sum_le_sum hper
           _ = _ := by rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hQle : (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B :=
      Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hl0.le _))
    have hterm1 : (Q : ℝ) * (2 * Real.sqrt x * Real.log x) ≤ 2 * x / (Real.log x) ^ A := by
      have hBA : A + 1 ≤ B := le_max_right b (A + 1)
      have hpow : (Real.log x) ^ A * Real.log x ≤ (Real.log x) ^ B := by
        calc (Real.log x) ^ A * Real.log x = (Real.log x) ^ (A + 1) := by rw [Real.rpow_add hl0, Real.rpow_one]
             _ ≤ (Real.log x) ^ B := Real.rpow_le_rpow_of_exponent_le hl1 hBA
      have hBpos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hl0 B
      have hApos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hl0 A
      calc (Q : ℝ) * (2 * Real.sqrt x * Real.log x)
          ≤ (Real.sqrt x / (Real.log x) ^ B) * (2 * Real.sqrt x * Real.log x) :=
            mul_le_mul_of_nonneg_right hQle (by positivity)
        _ = 2 * x * Real.log x / (Real.log x) ^ B := by
            ring_nf; rw [Real.sq_sqrt hx0.le]; ring
        _ ≤ 2 * x / (Real.log x) ^ A := by
            rw [div_le_div_iff₀ hBpos hApos]
            calc 2 * x * Real.log x * (Real.log x) ^ A = 2 * x * ((Real.log x) ^ A * Real.log x) := by ring
                 _ ≤ 2 * x * (Real.log x) ^ B := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hterm2 : ∑ q ∈ Icc 1 Q, (OAI.LargePrimeGaps.endpointError x q : ℝ) ≤ M * x / (Real.log x) ^ A := by
      calc _ ≤ ∑ q ∈ Icc 1 Q', (OAI.LargePrimeGaps.endpointError x q : ℝ) :=
             sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQQ') (fun _ _ _ => NNReal.coe_nonneg _)
           _ ≤ M * x * (Real.log x) ^ (-A) := hbv x hx_x0
           _ = M * x / (Real.log x) ^ A := by rw [Real.rpow_neg hl0.le, div_eq_mul_inv]
    calc ∑ q ∈ Icc 1 Q, progressionError x q (a q)
        ≤ 2 * x / (Real.log x) ^ A + M * x / (Real.log x) ^ A := hsum1.trans (add_le_add hterm1 hterm2)
      _ = (M + 2) * x / (Real.log x) ^ A := by ring
      _ ≤ (C₀ + M + 2) * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx0.le) (Real.rpow_nonneg hl0.le _)
  · have hlt : x < X₀ := lt_of_not_ge hlarge
    refine (hsmall x hx hlt.le a).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

lemma exists_admissible_tuple (k : ℕ) :
    ∃ H : Finset ℕ, k ≤ H.card ∧ (∀ a ∈ H, a ≤ k.factorial * k) ∧
      (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ 1 * x + 0 + a) := by
  let H : Finset ℕ := (Finset.range k).image (fun i => k.factorial * i)
  have hcard : H.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    exact Nat.mul_left_cancel (Nat.factorial_pos k) hij
  refine ⟨H, hcard.ge, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Finset.mem_range.mp hi))
  · intro p hp
    by_cases hpk : p ≤ k
    · refine ⟨1, fun a ha hdiv => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      have hpdvd : p ∣ k.factorial * i := dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hpk) i
      simp only [one_mul, add_zero] at hdiv
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpdvd).mpr hdiv)
    · have hpk' : k < p := lt_of_not_ge hpk
      let bad : Finset ℕ := H.image (fun a => (p - a % p) % p)
      have hlt : bad.card < (Finset.range p).card := by
        rw [Finset.card_range]
        exact Finset.card_image_le.trans_lt (hcard ▸ hpk')
      obtain ⟨x, hx, hxbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨x, fun a ha hdiv => hxbad ?_⟩
      simp only [one_mul, add_zero] at hdiv
      have hxp : x < p := Finset.mem_range.mp hx
      have hap : a % p < p := Nat.mod_lt a hp.pos
      have hdiv_xr : p ∣ x + a % p := by
        have heq : x + a = p * (a / p) + (x + a % p) := by
          have := Nat.div_add_mod a p
          omega
        rw [heq] at hdiv
        exact (Nat.dvd_add_iff_right (dvd_mul_right p (a / p))).mpr hdiv
      have hxeq : x = (p - a % p) % p := by
        obtain ⟨m, hm⟩ := hdiv_xr
        by_cases ha0 : a % p = 0
        · rw [ha0, Nat.sub_zero, Nat.mod_self]
          rw [ha0, add_zero] at hm
          rcases m with _ | m
          · omega
          · simp [Nat.mul_succ] at hm; omega
        · have hsub : p - a % p < p := by omega
          rw [Nat.mod_eq_of_lt hsub]
          rcases m with _ | _ | m
          · omega
          · omega
          · simp [Nat.mul_succ] at hm; omega
      exact Finset.mem_image.mpr ⟨a, ha, hxeq.symm⟩

lemma gpy_of_maynard
    (hmaynard : ∀ r : ℕ, ∃ k : ℕ, ∀ (H : Finset ℕ) (M b : ℕ), k ≤ H.card → 0 < M →
      (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a) →
      ∀ N : ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M * x + b + a).Prime).card) :
    MapClusterPt 0 Filter.atTop Erdos5.normalizedGap := by
  obtain ⟨k, hk⟩ := hmaynard 2
  obtain ⟨H, hcard, hbound, hadm⟩ := exists_admissible_tuple k
  let W : ℕ := k.factorial * k
  rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [Filter.frequently_atTop]
  intro i₀
  let i₁ : ℕ := max (max 2 i₀) (⌈Real.exp (((W : ℝ) + 1) / ε)⌉₊ + 1)
  obtain ⟨x, hxN, htwo⟩ := hk H 1 0 hcard Nat.one_pos hadm (Nat.nth Nat.Prime i₁)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le Nat.one_lt_two htwo)
  wlog hab_lt : a < b generalizing a b
  · exact this b hb a ha hab.symm (by omega)
  have hpa : (x + a).Prime := by simpa using (Finset.mem_filter.mp ha).2
  have hpb : (x + b).Prime := by simpa using (Finset.mem_filter.mp hb).2
  have haW : a ≤ W := hbound a (Finset.mem_filter.mp ha).1
  have hbW : b ≤ W := hbound b (Finset.mem_filter.mp hb).1
  obtain ⟨i, hi⟩ : ∃ i : ℕ, Nat.nth Nat.Prime i = x + a := Nat.subset_range_nth hpa
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Nat.nth Nat.Prime j = x + b := Nat.subset_range_nth hpb
  have hnth := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hij : i < j := hnth.lt_iff_lt.mp (by rw [hi, hj]; omega)
  have hnext : Nat.nth Nat.Prime (i + 1) ≤ x + b := hj ▸ hnth.monotone (by omega)
  have hi₁_lt : i₁ < i := hnth.lt_iff_lt.mp (show Nat.nth Nat.Prime i₁ < Nat.nth Nat.Prime i by
    rw [hi]; omega)
  have hi₀_le : i₀ ≤ i := ((le_max_right 2 i₀).trans (le_max_left _ _)).trans hi₁_lt.le
  have hi2 : 2 ≤ i := ((le_max_left 2 i₀).trans (le_max_left _ _)).trans hi₁_lt.le
  have hexp_lt : Real.exp (((W : ℝ) + 1) / ε) < (i : ℝ) := by
    have hceil : ⌈Real.exp (((W : ℝ) + 1) / ε)⌉₊ < i :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hi₁_lt.le)
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hceil)
  have hlog_gt : ((W : ℝ) + 1) / ε < Real.log (i : ℝ) := by
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    simpa using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have hgap : primeGap i ≤ W := by
    unfold primeGap
    omega
  have hnorm_lt : Erdos5.normalizedGap i < ε := by
    have hgap' : (primeGap i : ℝ) ≤ W := by exact_mod_cast hgap
    have hmul : ((W : ℝ) + 1) < ε * Real.log (i : ℝ) := by
      have := (div_lt_iff₀ hε).mp hlog_gt
      linarith
    have hn : Erdos5.normalizedGap i = (primeGap i : ℝ) / Real.log (i : ℝ) := rfl
    rw [hn, div_lt_iff₀ hlog_pos]
    linarith
  refine ⟨i, hi₀_le, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (Erdos5.normalizedGap_nonneg i)]
  exact hnorm_lt

end BridgeAndGlue
end MaynardH2

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.goldston_pintz_yildirim := by
  exact MaynardH2.gpy_of_maynard
    (MaynardH2.maynard_tao (MaynardH2.hasBombieriVinogradov_of_oai OAI.LargePrimeGaps.bombieriVinogradov))
