import FormalConjectures.Wikipedia.CramerConjecture

/-!
# Baker-Harman-Pintz Prime Gap Bound: Sieve and Buchstab Infrastructure

This file develops the finite sifting function `S(A, z)`, exact Buchstab identities
(single-step, selective multi-index, and two-step), Legendre/Mobius inclusion-exclusion,
general lower/upper sieve weight bounds, Type I interval remainder estimates, Harman
comparison principles, and the reduction from the short-interval sifting lower bound
`bhp_sift_lower` to `CramerConjecture.cramer_conjecture.variants.baker_harman_pintz`.
-/

-- Problem: Baker–Harman–Pintz Bound
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/CramerConjecture.lean:144 (declaration CramerConjecture.cramer_conjecture.variants.baker_harman_pintz)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Real Asymptotics

namespace OMA.BHP

/-- Elements of `A` with no prime factor strictly below `z` (the `z`-rough numbers in `A`). -/
def sift (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  A.filter (fun n => ∀ p < z, p.Prime → ¬ p ∣ n)

/-- The sifting function `S(A, z)`: count of `z`-rough elements of `A`. -/
def siftCount (A : Finset ℕ) (z : ℕ) : ℕ :=
  (sift A z).card

/-- Multiples of `d` in `A`, usually denoted `A_d`. -/
def multSet (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter (fun n => d ∣ n)

lemma mem_sift {A : Finset ℕ} {z n : ℕ} :
    n ∈ sift A z ↔ n ∈ A ∧ ∀ p < z, p.Prime → ¬ p ∣ n := by
  simp [sift]

lemma mem_multSet {A : Finset ℕ} {d n : ℕ} :
    n ∈ multSet A d ↔ n ∈ A ∧ d ∣ n := by
  simp [multSet]

lemma multSet_multSet (A : Finset ℕ) {d e : ℕ} (hcop : Nat.Coprime d e) :
    multSet (multSet A d) e = multSet A (d * e) := by
  ext n
  simp only [mem_multSet, and_assoc]
  constructor
  · rintro ⟨hn, hd, he⟩
    exact ⟨hn, hcop.mul_dvd_of_dvd_of_dvd hd he⟩
  · rintro ⟨hn, hde⟩
    exact ⟨hn, dvd_of_mul_right_dvd hde, dvd_of_mul_left_dvd hde⟩

lemma sift_anti (A : Finset ℕ) {w z : ℕ} (hwz : w ≤ z) :
    sift A z ⊆ sift A w := by
  intro n hn
  rw [mem_sift] at hn ⊢
  exact ⟨hn.1, fun p hp => hn.2 p (lt_of_lt_of_le hp hwz)⟩

lemma siftCount_anti (A : Finset ℕ) {w z : ℕ} (hwz : w ≤ z) :
    siftCount A z ≤ siftCount A w :=
  Finset.card_le_card (sift_anti A hwz)

lemma prime_of_mem_sift {A : Finset ℕ} {z n : ℕ}
    (hn : n ∈ sift A z) (h2 : 2 ≤ n) (hlt : n < z * z) : n.Prime := by
  by_contra hnp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hltz : n.minFac < z := by nlinarith [sq n.minFac]
  exact (mem_sift.mp hn).2 n.minFac hltz hp (Nat.minFac_dvd n)

lemma exists_prime_of_siftCount_pos {x y z : ℕ}
    (hx : 2 ≤ x) (hyz : y ≤ z * z) (hpos : 0 < siftCount (Finset.Ico x y) z) :
    ∃ q ∈ Finset.Ico x y, q.Prime := by
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  have hqI : q ∈ Finset.Ico x y := (mem_sift.mp hq).1
  have hbounds := Finset.mem_Ico.mp hqI
  exact ⟨q, hqI, prime_of_mem_sift hq (by omega) (by omega)⟩

/-- Exact set-theoretic Buchstab partition: elements of `S(A, w) \ S(A, z)` are
partitioned by their least prime factor `p ∈ [w, z)`. -/
lemma buchstab_partition (A : Finset ℕ) (w z : ℕ) :
    sift A w \ sift A z =
      ((Finset.Ico w z).filter Nat.Prime).biUnion (fun p => sift (multSet A p) p) := by
  ext n
  simp only [Finset.mem_sdiff, mem_sift, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_Ico, mem_multSet]
  constructor
  · rintro ⟨⟨hnA, hno_lt_w⟩, hnot_z⟩
    have hex : ∃ q, q.Prime ∧ q ∣ n := by
      by_contra hnone
      push Not at hnone
      exact hnot_z ⟨hnA, fun p _ hp => hnone p hp⟩
    classical
    let p := Nat.find hex
    have hp_spec : p.Prime ∧ p ∣ n := Nat.find_spec hex
    have hp_min : ∀ r < p, r.Prime → ¬ r ∣ n := fun r hr hpr hdvd =>
      Nat.find_min hex hr ⟨hpr, hdvd⟩
    have hpw : w ≤ p := by
      by_contra hlt
      exact hno_lt_w p (by omega) hp_spec.1 hp_spec.2
    have hpz : p < z := by
      by_contra hge
      apply hnot_z
      refine ⟨hnA, fun q hqz hqp hdvd => ?_⟩
      exact hp_min q (by omega) hqp hdvd
    exact ⟨p, ⟨⟨hpw, hpz⟩, hp_spec.1⟩, ⟨hnA, hp_spec.2⟩, hp_min⟩
  · rintro ⟨p, ⟨⟨hpw, hpz⟩, hp⟩, ⟨hnA, hpdvd⟩, hno_lt_p⟩
    refine ⟨⟨hnA, fun r hr => hno_lt_p r (lt_of_lt_of_le hr hpw)⟩, ?_⟩
    rintro ⟨_, hno_lt_z⟩
    exact hno_lt_z p hpz hp hpdvd

/-- Buchstab identity in `ℕ`: `S(A, w) = S(A, z) + ∑_{w ≤ p < z} S(A_p, p)`. -/
theorem buchstab_identity (A : Finset ℕ) {w z : ℕ} (hwz : w ≤ z) :
    siftCount A w =
      siftCount A z +
        ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, siftCount (multSet A p) p := by
  have hsub : sift A z ⊆ sift A w := sift_anti A hwz
  have hdisj : Set.PairwiseDisjoint (↑((Finset.Ico w z).filter Nat.Prime) : Set ℕ)
      (fun p => sift (multSet A p) p) := by
    intro p1 hp1 p2 hp2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
    change Disjoint (sift (multSet A p1) p1) (sift (multSet A p2) p2)
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [mem_sift, mem_multSet] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hn2.2 p1 hlt hp1.2 hn1.1.2
    · exact hn1.2 p2 hgt hp2.2 hn2.1.2
  have hcard_sdiff : (sift A w \ sift A z).card =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, siftCount (multSet A p) p := by
    rw [buchstab_partition A w z, Finset.card_biUnion hdisj]
    rfl
  unfold siftCount at hcard_sdiff ⊢
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Buchstab identity in `ℝ`: `S(A, z) = S(A, w) - ∑_{w ≤ p < z} S(A_p, p)`. -/
theorem buchstab_identity_real (A : Finset ℕ) {w z : ℕ} (hwz : w ≤ z) :
    (siftCount A z : ℝ) =
      (siftCount A w : ℝ) -
        ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) p : ℝ) := by
  have h := buchstab_identity A hwz
  have h' : (siftCount A w : ℝ) =
      (siftCount A z : ℝ) +
        ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) p : ℝ) := by
    exact_mod_cast h
  linarith

/-- Selective Buchstab expansion over an arbitrary index set `S`: expands `S(A_d, z d)`
down to `w d` for every `d ∈ S`. -/
theorem buchstab_sum_expand (A : Finset ℕ) (S : Finset ℕ) (w z : ℕ → ℕ)
    (hwz : ∀ d ∈ S, w d ≤ z d) :
    ∑ d ∈ S, (siftCount (multSet A d) (z d) : ℝ) =
      ∑ d ∈ S, (siftCount (multSet A d) (w d) : ℝ) -
        ∑ d ∈ S, ∑ p ∈ (Finset.Ico (w d) (z d)).filter Nat.Prime,
          (siftCount (multSet (multSet A d) p) p : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact buchstab_identity_real (multSet A d) (hwz d hd)

/-- Product of all primes strictly below `z`, denoted `P(z)`. -/
def primorialBelow (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range z).filter Nat.Prime, p

lemma primorialBelow_pos (z : ℕ) : 0 < primorialBelow z :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma prime_dvd_primorialBelow_iff {z p : ℕ} (hp : p.Prime) :
    p ∣ primorialBelow z ↔ p < z := by
  unfold primorialBelow
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rw [Finset.mem_filter, Finset.mem_range] at hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
    omega
  · intro hlt
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩)

lemma coprime_primorialBelow_iff {z n : ℕ} :
    Nat.Coprime n (primorialBelow z) ↔ ∀ p < z, p.Prime → ¬ p ∣ n := by
  constructor
  · intro hcop p hpz hp hpn
    have hpp : p ∣ primorialBelow z := (prime_dvd_primorialBelow_iff hp).mpr hpz
    have hp1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpn hpp
    exact hp.not_dvd_one hp1
  · intro hno
    rw [Nat.Coprime]
    by_contra hne
    set g := Nat.gcd n (primorialBelow z)
    have hp : g.minFac.Prime := Nat.minFac_prime hne
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hpn : g.minFac ∣ n := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpp : g.minFac ∣ primorialBelow z := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hlt : g.minFac < z := (prime_dvd_primorialBelow_iff hp).mp hpp
    exact hno g.minFac hlt hp hpn

lemma mem_sift_iff_coprime {A : Finset ℕ} {z n : ℕ} :
    n ∈ sift A z ↔ n ∈ A ∧ Nat.Coprime n (primorialBelow z) := by
  rw [mem_sift, coprime_primorialBelow_iff]

lemma sift_eq_filter_coprime (A : Finset ℕ) (z : ℕ) :
    sift A z = A.filter (fun n => Nat.Coprime n (primorialBelow z)) := by
  ext n
  simp [mem_sift_iff_coprime]

/-- Divisor-sum interchange identity for any positive modulus `P` and weight `lam`. -/
lemma sum_divisors_mul_card_multSet (A : Finset ℕ) {P : ℕ} (hP : 0 < P) (lam : ℕ → ℝ) :
    ∑ d ∈ P.divisors, lam d * (multSet A d).card =
      ∑ n ∈ A, ∑ d ∈ (Nat.gcd n P).divisors, lam d := by
  have h1 : ∀ d ∈ P.divisors,
      lam d * (multSet A d).card = ∑ n ∈ A, if d ∣ n then lam d else 0 := by
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp [Finset.mem_filter, Nat.mem_divisors, hP.ne', Nat.gcd_ne_zero_right hP.ne',
    Nat.dvd_gcd_iff, and_comm]

/-- General lower-bound sieve inequality for arbitrary weights `lam`. -/
theorem sieve_lower_bound (A : Finset ℕ) (z : ℕ) (lam : ℕ → ℝ)
    (hlam : ∀ n ∈ A,
      ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, lam d ≤
        if Nat.Coprime n (primorialBelow z) then (1 : ℝ) else 0) :
    ∑ d ∈ (primorialBelow z).divisors, lam d * (multSet A d).card ≤ (siftCount A z : ℝ) := by
  rw [sum_divisors_mul_card_multSet A (primorialBelow_pos z) lam]
  calc ∑ n ∈ A, ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, lam d
      ≤ ∑ n ∈ A, (if Nat.Coprime n (primorialBelow z) then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hlam
    _ = (siftCount A z : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← sift_eq_filter_coprime]
        rfl

/-- General upper-bound sieve inequality for arbitrary weights `lam`. -/
theorem sieve_upper_bound (A : Finset ℕ) (z : ℕ) (lam : ℕ → ℝ)
    (hlam : ∀ n ∈ A,
      (if Nat.Coprime n (primorialBelow z) then (1 : ℝ) else 0) ≤
        ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, lam d) :
    (siftCount A z : ℝ) ≤ ∑ d ∈ (primorialBelow z).divisors, lam d * (multSet A d).card := by
  rw [sum_divisors_mul_card_multSet A (primorialBelow_pos z) lam]
  calc (siftCount A z : ℝ)
      = ∑ n ∈ A, (if Nat.Coprime n (primorialBelow z) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← sift_eq_filter_coprime]
        rfl
    _ ≤ ∑ n ∈ A, ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, lam d :=
        Finset.sum_le_sum hlam

/-- Legendre sieve identity: `S(A, z) = ∑_{d ∣ P(z)} μ(d) |A_d|`. -/
theorem legendre_identity (A : Finset ℕ) (z : ℕ) :
    (siftCount A z : ℝ) =
      ∑ d ∈ (primorialBelow z).divisors,
        (ArithmeticFunction.moebius d : ℝ) * (multSet A d).card := by
  have hpoint : ∀ n ∈ A,
      ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, (ArithmeticFunction.moebius d : ℝ) =
        if Nat.Coprime n (primorialBelow z) then (1 : ℝ) else 0 := by
    intro n _
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
        (Nat.gcd n (primorialBelow z)) =
        (1 : ArithmeticFunction ℤ) (Nat.gcd n (primorialBelow z)) := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    have hsum_int : ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors,
        ArithmeticFunction.moebius d =
        if Nat.gcd n (primorialBelow z) = 1 then (1 : ℤ) else 0 := by
      have hlhs : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
          (Nat.gcd n (primorialBelow z)) =
          ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors, ArithmeticFunction.moebius d := by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
          ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hq : Nat.gcd n (primorialBelow z) / d ≠ 0 := by
          have hg0 : 0 < Nat.gcd n (primorialBelow z) :=
            Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right (primorialBelow_pos z).ne')
          have hdle : d ≤ Nat.gcd n (primorialBelow z) :=
            Nat.le_of_dvd hg0 (Nat.dvd_of_mem_divisors hd)
          have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
          exact (Nat.div_pos hdle hd0).ne'
        simp [ArithmeticFunction.zeta_apply, hq]
      rw [← hlhs, hmul, ArithmeticFunction.one_apply]
    have hsum_real : ∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors,
        (ArithmeticFunction.moebius d : ℝ) =
        if Nat.gcd n (primorialBelow z) = 1 then (1 : ℝ) else 0 := by
      have hcast : ((∑ d ∈ (Nat.gcd n (primorialBelow z)).divisors,
          ArithmeticFunction.moebius d : ℤ) : ℝ) =
          ((if Nat.gcd n (primorialBelow z) = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
        congrArg (Int.cast (R := ℝ)) hsum_int
      push_cast at hcast
      simpa [apply_ite] using hcast
    simpa [Nat.Coprime] using hsum_real
  exact le_antisymm
    (sieve_upper_bound A z _ fun n hn => (hpoint n hn).ge)
    (sieve_lower_bound A z _ fun n hn => (hpoint n hn).le)

/-- Exact count of multiples of `d > 0` in the half-open interval `[x, y)`. -/
lemma card_multSet_Ico {x y d : ℕ} (hd : 0 < d) :
    (multSet (Finset.Ico x y) d).card = (y + d - 1) / d - (x + d - 1) / d := by
  have heq : multSet (Finset.Ico x y) d =
      (Finset.Ico ((x + d - 1) / d) ((y + d - 1) / d)).image (fun k => d * k) := by
    ext n
    simp only [mem_multSet, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hxn, hny⟩, ⟨k, rfl⟩⟩
      have hmul : d * (k + 1) = d * k + d := by ring
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · have h1 : x + d - 1 < d * (k + 1) := by omega
        have h2 : (x + d - 1) / d < k + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
        omega
      · have h1 : d * (k + 1) ≤ y + d - 1 := by omega
        have h2 : k + 1 ≤ (y + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
        omega
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have h1 : x + d - 1 < d * ((x + d - 1) / d + 1) := Nat.lt_mul_div_succ (x + d - 1) hd
        have h2 : d * ((x + d - 1) / d + 1) ≤ d * (k + 1) := Nat.mul_le_mul_left d (by omega)
        have h3 : d * (k + 1) = d * k + d := by ring
        omega
      · have h1 : d * (k + 1) ≤ d * ((y + d - 1) / d) := Nat.mul_le_mul_left d (by omega)
        have h2 : d * ((y + d - 1) / d) ≤ y + d - 1 := Nat.mul_div_le (y + d - 1) d
        have h3 : d * (k + 1) = d * k + d := by ring
        omega
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ico]

/-- Type I interval remainder bound: `||A_d| - (y - x)/d| ≤ 1` for `A = [x, y)` and `d > 0`. -/
theorem card_multSet_Ico_error {x y d : ℕ} (hxy : x ≤ y) (hd : 0 < d) :
    |((multSet (Finset.Ico x y) d).card : ℝ) - ((y - x : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  rw [card_multSet_Ico hd]
  set a := (x + d - 1) / d
  set b := (y + d - 1) / d
  have hab : a ≤ b := Nat.div_le_div_right (by omega)
  have ha1 : d * a ≤ x + d - 1 := Nat.mul_div_le (x + d - 1) d
  have ha2 : x + d - 1 < d * (a + 1) := Nat.lt_mul_div_succ (x + d - 1) hd
  have hb1 : d * b ≤ y + d - 1 := Nat.mul_div_le (y + d - 1) d
  have hb2 : y + d - 1 < d * (b + 1) := Nat.lt_mul_div_succ (y + d - 1) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha1' : (d : ℝ) * (a : ℝ) ≤ (x : ℝ) + (d : ℝ) - 1 := by
    have : d * a + 1 ≤ x + d := by omega
    have hcast : ((d * a + 1 : ℕ) : ℝ) ≤ ((x + d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have ha2' : (x : ℝ) - 1 < (d : ℝ) * (a : ℝ) := by
    have hmul : d * (a + 1) = d * a + d := by ring
    have : x ≤ d * a := by omega
    have hcast : (x : ℝ) ≤ ((d * a : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hb1' : (d : ℝ) * (b : ℝ) ≤ (y : ℝ) + (d : ℝ) - 1 := by
    have : d * b + 1 ≤ y + d := by omega
    have hcast : ((d * b + 1 : ℕ) : ℝ) ≤ ((y + d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hb2' : (y : ℝ) - 1 < (d : ℝ) * (b : ℝ) := by
    have hmul : d * (b + 1) = d * b + d := by ring
    have : y ≤ d * b := by omega
    have hcast : (y : ℝ) ≤ ((d * b : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hba_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  have hyx_cast : ((y - x : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := Nat.cast_sub hxy
  have hdiv : ((y : ℝ) - (x : ℝ)) / (d : ℝ) * (d : ℝ) = (y : ℝ) - (x : ℝ) :=
    div_mul_cancel₀ _ hd_pos.ne'
  rw [hba_cast, hyx_cast, abs_le]
  constructor <;> nlinarith

/-- Type I interval sieve approximation: replacing `|A_d|` by `(y - x) / d` incurs
total error at most `∑_{d ∣ P(z)} |lam d|`. -/
theorem sieve_sum_interval_approx {x y : ℕ} (hxy : x ≤ y) (z : ℕ) (lam : ℕ → ℝ) :
    |∑ d ∈ (primorialBelow z).divisors, lam d * (multSet (Finset.Ico x y) d).card -
      ((y - x : ℕ) : ℝ) * ∑ d ∈ (primorialBelow z).divisors, lam d / (d : ℝ)| ≤
      ∑ d ∈ (primorialBelow z).divisors, |lam d| := by
  have hmain : ((y - x : ℕ) : ℝ) * ∑ d ∈ (primorialBelow z).divisors, lam d / (d : ℝ) =
      ∑ d ∈ (primorialBelow z).divisors, lam d * (((y - x : ℕ) : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ (primorialBelow z).divisors,
          (lam d * (multSet (Finset.Ico x y) d).card - lam d * (((y - x : ℕ) : ℝ) / (d : ℝ)))|
      ≤ ∑ d ∈ (primorialBelow z).divisors,
          |lam d * (multSet (Finset.Ico x y) d).card - lam d * (((y - x : ℕ) : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (primorialBelow z).divisors, |lam d| := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← mul_sub, abs_mul]
        have herr := card_multSet_Ico_error hxy (Nat.pos_of_mem_divisors hd)
        calc |lam d| * |((multSet (Finset.Ico x y) d).card : ℝ) - ((y - x : ℕ) : ℝ) / (d : ℝ)|
            ≤ |lam d| * 1 := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
          _ = |lam d| := mul_one _

/-- The primorial `P(z)` is squarefree. -/
lemma squarefree_primorialBelow (z : ℕ) : Squarefree (primorialBelow z) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p.Prime := Nat.prime_iff.mpr (Nat.irreducible_iff_prime.mp hp)
  have hp_lt : p < z := (prime_dvd_primorialBelow_iff hpn).mp (dvd_of_mul_left_dvd hpp)
  have hmem : p ∈ (Finset.range z).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hpn⟩
  have hsplit : primorialBelow z = p * ∏ q ∈ ((Finset.range z).filter Nat.Prime).erase p, q := by
    unfold primorialBelow
    exact (Finset.mul_prod_erase _ _ hmem).symm
  rw [hsplit] at hpp
  have hdvd : p ∣ ∏ q ∈ ((Finset.range z).filter Nat.Prime).erase p, q :=
    (mul_dvd_mul_iff_left hpn.ne_zero).mp hpp
  obtain ⟨q, hq, hpq⟩ := (hpn.prime.dvd_finsetProd_iff _).mp hdvd
  rw [Finset.mem_erase, Finset.mem_filter] at hq
  exact hq.1 ((Nat.prime_dvd_prime_iff_eq hpn hq.2.2).mp hpq).symm

/-- Truncated Mobius weights for Brun's pure sieve of level `r`. -/
def brunWeight (r d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ r then (ArithmeticFunction.moebius d : ℝ) else 0

/-- Alternating sum over subsets of a nonempty finite set truncated at cardinality `r`. -/
lemma sum_powerset_card_le_alternating {α : Type*} [DecidableEq α]
    {T : Finset α} (hT : T.Nonempty) (r : ℕ) :
    ∑ S ∈ T.powerset, (if S.card ≤ r then (-1 : ℝ) ^ S.card else 0) =
      (-1 : ℝ) ^ r * ((T.erase hT.choose).powerset.filter (fun S => S.card = r)).card := by
  set a := hT.choose
  have ha : a ∈ T := hT.choose_spec
  set T' := T.erase a
  have haT' : a ∉ T' := Finset.notMem_erase a T
  have hT_eq : T = insert a T' := (Finset.insert_erase ha).symm
  have hpow : T.powerset = T'.powerset ∪ T'.powerset.image (insert a) := by
    rw [hT_eq, Finset.powerset_insert]
  have hdisj : Disjoint T'.powerset (T'.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_image] at hS2
    obtain ⟨U, _, rfl⟩ := hS2
    exact haT' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a U))
  have hinj : Set.InjOn (insert a) (T'.powerset : Set (Finset α)) := by
    intro U1 hU1 U2 hU2 heq
    have h1 : a ∉ U1 := fun h => haT' (Finset.mem_powerset.mp hU1 h)
    have h2 : a ∉ U2 := fun h => haT' (Finset.mem_powerset.mp hU2 h)
    have := congrArg (fun X => X.erase a) heq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
  have hsecond :
      ∑ S ∈ T'.powerset, (if (insert a S).card ≤ r then (-1 : ℝ) ^ (insert a S).card else 0) =
        - ∑ S ∈ T'.powerset, (if S.card < r then (-1 : ℝ) ^ S.card else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => haT' (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem haS]
    by_cases hlt : S.card < r
    · have hle : S.card + 1 ≤ r := hlt
      simp [hlt, hle, pow_succ]
    · have hnle : ¬ S.card + 1 ≤ r := by omega
      simp [hlt, hnle]
  rw [hsecond]
  have hfirst :
      ∑ S ∈ T'.powerset, (if S.card ≤ r then (-1 : ℝ) ^ S.card else 0) =
        ∑ S ∈ T'.powerset, (if S.card < r then (-1 : ℝ) ^ S.card else 0) +
        ∑ S ∈ T'.powerset, (if S.card = r then (-1 : ℝ) ^ S.card else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rcases lt_trichotomy S.card r with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · have h1 : ¬ S.card ≤ r := by omega
      have h2 : ¬ S.card < r := by omega
      have h3 : S.card ≠ r := by omega
      simp [h1, h2, h3]
  rw [hfirst]
  have hcancel :
      (∑ S ∈ T'.powerset, if S.card < r then (-1 : ℝ) ^ S.card else 0) +
      (∑ S ∈ T'.powerset, if S.card = r then (-1 : ℝ) ^ S.card else 0) +
      -(∑ S ∈ T'.powerset, if S.card < r then (-1 : ℝ) ^ S.card else 0) =
      ∑ S ∈ T'.powerset, if S.card = r then (-1 : ℝ) ^ S.card else 0 := by ring
  rw [hcancel, ← Finset.sum_filter]
  have hconst : ∑ S ∈ T'.powerset.filter (fun S => S.card = r), (-1 : ℝ) ^ S.card =
      ∑ _S ∈ T'.powerset.filter (fun S => S.card = r), (-1 : ℝ) ^ r := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For squarefree `m`, summing `brunWeight r d` over `d ∣ m` reduces to the truncated
alternating sum over subsets of `m.primeFactors`. -/
lemma sum_divisors_brunWeight_of_squarefree {m : ℕ} (hm : Squarefree m) (r : ℕ) :
    ∑ d ∈ m.divisors, brunWeight r d =
      ∑ S ∈ m.primeFactors.powerset, (if S.card ≤ r then (-1 : ℝ) ^ S.card else 0) := by
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Nat.mem_divisors]
    refine ⟨?_, hm.ne_zero⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS))
      (Nat.prod_primeFactors_dvd m)
  · intro S1 hS1 S2 hS2 heq
    ext p
    have hprime1 : ∀ q ∈ S1, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS1 hq)
    have hprime2 : ∀ q ∈ S2, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS2 hq)
    constructor
    · intro hp1
      have hp : p.Prime := hprime1 p hp1
      have hdvd : p ∣ ∏ q ∈ S2, q := by
        rw [← heq]
        exact Finset.dvd_prod_of_mem _ hp1
      obtain ⟨q, hq2, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hprime2 q hq2)).mp hpq
      rwa [hpeq]
    · intro hp2
      have hp : p.Prime := hprime2 p hp2
      have hdvd : p ∣ ∏ q ∈ S1, q := by
        rw [heq]
        exact Finset.dvd_prod_of_mem _ hp2
      obtain ⟨q, hq1, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hprime1 q hq1)).mp hpq
      rwa [hpeq]
  · intro d hd
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdsf : Squarefree d := hm.squarefree_of_dvd hd_dvd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hm.ne_zero), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hdsf
  · intro S hS
    have hprimeS : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hprod_pos : ∏ p ∈ S, p ≠ 0 :=
      (Finset.prod_pos fun p hp => (hprimeS p hp).pos).ne'
    have hpf : (∏ p ∈ S, p).primeFactors = S := by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hprimeS q hq)).mp hpq
        rwa [hpeq]
      · intro hpS
        exact ⟨hprimeS p hpS, Finset.dvd_prod_of_mem _ hpS, hprod_pos⟩
    have hsf : Squarefree (∏ p ∈ S, p) :=
      hm.squarefree_of_dvd (dvd_trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hS))
        (Nat.prod_primeFactors_dvd m))
    unfold brunWeight
    rw [hpf]
    by_cases hcard : S.card ≤ r
    · simp only [hcard, ↓reduceIte]
      have hmob : ArithmeticFunction.moebius (∏ p ∈ S, p) =
          (-1 : ℤ) ^ ArithmeticFunction.cardFactors (∏ p ∈ S, p) :=
        ArithmeticFunction.moebius_apply_of_squarefree hsf
      have hcf : ArithmeticFunction.cardFactors (∏ p ∈ S, p) = S.card := by
        clear hpf hsf hmob hcard hprod_pos hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a T haT ih =>
          have ha : a.Prime := hprimeS a (Finset.mem_insert_self a T)
          have hT : ∀ q ∈ T, q.Prime := fun q hq => hprimeS q (Finset.mem_insert_of_mem hq)
          have hTpos : ∏ q ∈ T, q ≠ 0 := (Finset.prod_pos fun q hq => (hT q hq).pos).ne'
          rw [Finset.prod_insert haT, Finset.card_insert_of_notMem haT,
            ArithmeticFunction.cardFactors_mul ha.ne_zero hTpos,
            ArithmeticFunction.cardFactors_apply_prime ha, ih hT]
          omega
      rw [hmob, hcf]
      push_cast
      rfl
    · simp [hcard]

/-- Brun's pure sieve lower bound (odd truncation `2k + 1`). -/
theorem brun_pure_lower (A : Finset ℕ) (z k : ℕ) :
    ∑ d ∈ (primorialBelow z).divisors, brunWeight (2 * k + 1) d * (multSet A d).card ≤
      (siftCount A z : ℝ) := by
  refine sieve_lower_bound A z (brunWeight (2 * k + 1)) fun n _ => ?_
  set g := Nat.gcd n (primorialBelow z)
  have hgsf : Squarefree g := (squarefree_primorialBelow z).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  rw [sum_divisors_brunWeight_of_squarefree hgsf (2 * k + 1)]
  by_cases hg1 : g = 1
  · have hcop : Nat.Coprime n (primorialBelow z) := hg1
    rw [if_pos hcop]
    simp [hg1]
  · have hcop : ¬ Nat.Coprime n (primorialBelow z) := hg1
    simp only [hcop, ↓reduceIte]
    have hne : g.primeFactors.Nonempty := by
      refine ⟨g.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hg1, Nat.minFac_dvd g, hgsf.ne_zero⟩⟩
    rw [sum_powerset_card_le_alternating hne (2 * k + 1)]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hodd]
    have hnn : (0 : ℝ) ≤ ((g.primeFactors.erase hne.choose).powerset.filter
        (fun S => S.card = 2 * k + 1)).card := Nat.cast_nonneg _
    linarith

/-- Brun's pure sieve upper bound (even truncation `2k`). -/
theorem brun_pure_upper (A : Finset ℕ) (z k : ℕ) :
    (siftCount A z : ℝ) ≤
      ∑ d ∈ (primorialBelow z).divisors, brunWeight (2 * k) d * (multSet A d).card := by
  refine sieve_upper_bound A z (brunWeight (2 * k)) fun n _ => ?_
  set g := Nat.gcd n (primorialBelow z)
  have hgsf : Squarefree g := (squarefree_primorialBelow z).squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  rw [sum_divisors_brunWeight_of_squarefree hgsf (2 * k)]
  by_cases hg1 : g = 1
  · have hcop : Nat.Coprime n (primorialBelow z) := hg1
    rw [if_pos hcop]
    simp [hg1]
  · have hcop : ¬ Nat.Coprime n (primorialBelow z) := hg1
    simp only [hcop, ↓reduceIte]
    have hne : g.primeFactors.Nonempty := by
      refine ⟨g.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hg1, Nat.minFac_dvd g, hgsf.ne_zero⟩⟩
    rw [sum_powerset_card_le_alternating hne (2 * k)]
    have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [heven, one_mul]
    exact Nat.cast_nonneg _

/-- Two-step Buchstab identity in `ℝ` for `v ≤ w ≤ z`. -/
theorem buchstab_two_step_real (A : Finset ℕ) {v w z : ℕ} (hvw : v ≤ w) (hwz : w ≤ z) :
    (siftCount A z : ℝ) =
      (siftCount A w : ℝ)
        - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ)
        + ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
            ∑ q ∈ (Finset.Ico v p).filter Nat.Prime,
              (siftCount (multSet A (p * q)) q : ℝ) := by
  rw [buchstab_identity_real A hwz]
  have hinner :
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) p : ℝ) =
        ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ) -
        ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ (Finset.Ico v p).filter Nat.Prime, (siftCount (multSet A (p * q)) q : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hvp : v ≤ p := le_trans hvw (Finset.mem_Ico.mp hp'.1).1
    rw [buchstab_identity_real (multSet A p) hvp]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_filter.mp hq
    have hqp : q < p := (Finset.mem_Ico.mp hq'.1).2
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp'.2 hq'.2).mpr (by omega)
    rw [multSet_multSet A hcop]
  linarith

/-- Harman sieve two-step lower bound: dropping nonnegative terms outside a chosen
region `keep p q` preserves a valid lower bound on `S(A, z)`. -/
theorem harman_two_step_lower (A : Finset ℕ) {v w z : ℕ} (hvw : v ≤ w) (hwz : w ≤ z)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep] :
    (siftCount A w : ℝ)
      - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ)
      + ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
            (siftCount (multSet A (p * q)) q : ℝ)
      ≤ (siftCount A z : ℝ) := by
  rw [buchstab_two_step_real A hvw hwz]
  have hle :
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
          (siftCount (multSet A (p * q)) q : ℝ) ≤
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ (Finset.Ico v p).filter Nat.Prime,
          (siftCount (multSet A (p * q)) q : ℝ) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  linarith

/-- Harman comparison principle: if a lower-bound sieve functional `L_A ≤ S(A, z)`
matches a scaled positive comparison value `scale * L_B` up to error strictly
smaller than `scale * L_B`, then `S(A, z) > 0`. -/
theorem harman_comparison_pos {A : Finset ℕ} {z : ℕ} {L_A L_B scale err : ℝ}
    (hlow : L_A ≤ (siftCount A z : ℝ))
    (happrox : |L_A - scale * L_B| ≤ err)
    (hmain : err < scale * L_B) :
    0 < siftCount A z := by
  have h1 : scale * L_B - L_A ≤ err := (abs_sub_le_iff.mp happrox).2
  have hpos : (0 : ℝ) < (siftCount A z : ℝ) := by linarith
  exact_mod_cast hpos

/-- For `2 ≤ x`, `z ≤ x`, and `y ≤ z * z`, the `z`-rough integers in `[x, y)` are
precisely the primes in `[x, y)`. -/
lemma sift_Ico_eq_filter_prime {x y z : ℕ} (hx : 2 ≤ x) (hzx : z ≤ x) (hyz : y ≤ z * z) :
    sift (Finset.Ico x y) z = (Finset.Ico x y).filter Nat.Prime := by
  ext n
  simp only [mem_sift, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hxn, hny⟩, hrough⟩
    exact ⟨⟨hxn, hny⟩, prime_of_mem_sift
      (mem_sift.mpr ⟨Finset.mem_Ico.mpr ⟨hxn, hny⟩, hrough⟩) (by omega) (by omega)⟩
  · rintro ⟨⟨hxn, hny⟩, hnp⟩
    refine ⟨⟨hxn, hny⟩, fun p hpz hp hdvd => ?_⟩
    rcases hnp.eq_one_or_self_of_dvd p hdvd with rfl | rfl
    · exact hp.ne_one rfl
    · omega

/-- Exact prime count identity for `siftCount` on `[x, y)` when `2 ≤ x`, `z ≤ x`, and `y ≤ z^2`. -/
lemma siftCount_Ico_eq_prime_card {x y z : ℕ} (hx : 2 ≤ x) (hzx : z ≤ x) (hyz : y ≤ z * z) :
    siftCount (Finset.Ico x y) z = ((Finset.Ico x y).filter Nat.Prime).card := by
  unfold siftCount
  rw [sift_Ico_eq_filter_prime hx hzx hyz]

/-- Two-step Harman sieve lower-bound functional keeping pairs `(p, q)` satisfying `keep p q`. -/
noncomputable def harmanTwoStepLower (A : Finset ℕ) (v w z : ℕ)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep] : ℝ :=
  (siftCount A w : ℝ)
    - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ)
    + ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
          (siftCount (multSet A (p * q)) q : ℝ)

/-- Dropped-region loss in the two-step Buchstab identity. -/
noncomputable def harmanTwoStepLoss (A : Finset ℕ) (v w z : ℕ)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep] : ℝ :=
  ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
    ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => ¬ keep p q),
      (siftCount (multSet A (p * q)) q : ℝ)

/-- Exact Buchstab-loss decomposition of `harmanTwoStepLower`. -/
theorem harmanTwoStepLower_eq_sub_loss (A : Finset ℕ) {v w z : ℕ}
    (hvw : v ≤ w) (hwz : w ≤ z) (keep : ℕ → ℕ → Prop) [DecidableRel keep] :
    harmanTwoStepLower A v w z keep =
      (siftCount A z : ℝ) - harmanTwoStepLoss A v w z keep := by
  unfold harmanTwoStepLower harmanTwoStepLoss
  rw [buchstab_two_step_real A hvw hwz]
  have hsplit :
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
          (siftCount (multSet A (p * q)) q : ℝ) +
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => ¬ keep p q),
          (siftCount (multSet A (p * q)) q : ℝ) =
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ (Finset.Ico v p).filter Nat.Prime,
          (siftCount (multSet A (p * q)) q : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  linarith

/-- Triangle-inequality decomposition of the short-vs-long Harman two-step discrepancy into
the fundamental sieve discrepancy, the 1-variable prime-sum discrepancy, and the
2-variable bilinear discrepancy over the kept region. -/
theorem harmanTwoStepLower_diff_le (A B : Finset ℕ) (v w z : ℕ) (scale : ℝ)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep] :
    |harmanTwoStepLower A v w z keep - scale * harmanTwoStepLower B v w z keep| ≤
      |(siftCount A w : ℝ) - scale * (siftCount B w : ℝ)|
      + |∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ((siftCount (multSet A p) v : ℝ) - scale * (siftCount (multSet B p) v : ℝ))|
      + |∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
            ((siftCount (multSet A (p * q)) q : ℝ) -
              scale * (siftCount (multSet B (p * q)) q : ℝ))| := by
  unfold harmanTwoStepLower
  have h1 :
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ((siftCount (multSet A p) v : ℝ) - scale * (siftCount (multSet B p) v : ℝ)) =
        (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ)) -
        scale * (∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet B p) v : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have h2 :
      ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
            ((siftCount (multSet A (p * q)) q : ℝ) -
              scale * (siftCount (multSet B (p * q)) q : ℝ)) =
        (∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
            (siftCount (multSet A (p * q)) q : ℝ)) -
        scale * (∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
            (siftCount (multSet B (p * q)) q : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  set d0 : ℝ := (siftCount A w : ℝ) - scale * (siftCount B w : ℝ)
  set d1 : ℝ :=
    ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
      ((siftCount (multSet A p) v : ℝ) - scale * (siftCount (multSet B p) v : ℝ))
  set d2 : ℝ :=
    ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
      ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
        ((siftCount (multSet A (p * q)) q : ℝ) -
          scale * (siftCount (multSet B (p * q)) q : ℝ))
  have hrew :
      ((siftCount A w : ℝ)
        - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet A p) v : ℝ)
        + ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
            ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
              (siftCount (multSet A (p * q)) q : ℝ))
      - scale * ((siftCount B w : ℝ)
        - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (siftCount (multSet B p) v : ℝ)
        + ∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
            ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
              (siftCount (multSet B (p * q)) q : ℝ)) = d0 - d1 + d2 := by
    rw [h1, h2]
    dsimp [d0]
    ring
  rw [hrew]
  calc |d0 - d1 + d2| ≤ |d0 - d1| + |d2| := abs_add_le _ _
    _ ≤ (|d0| + |d1|) + |d2| := by gcongr; exact abs_sub d0 d1

/-- Harman's two-step sieve comparison theorem: if the dropped-region loss in the
comparison set `B` leaves strictly more mass than the scaled arithmetic discrepancies
on the fundamental, 1-variable, and 2-variable sums, then `S(A, z) > 0`. -/
theorem harman_two_step_comparison_pos {A B : Finset ℕ} {v w z : ℕ}
    {scale err0 err1 err2 : ℝ} (hvw : v ≤ w) (hwz : w ≤ z)
    (keep : ℕ → ℕ → Prop) [DecidableRel keep]
    (h0 : |(siftCount A w : ℝ) - scale * (siftCount B w : ℝ)| ≤ err0)
    (h1 : |∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ((siftCount (multSet A p) v : ℝ) - scale * (siftCount (multSet B p) v : ℝ))| ≤ err1)
    (h2 : |∑ p ∈ (Finset.Ico w z).filter Nat.Prime,
        ∑ q ∈ ((Finset.Ico v p).filter Nat.Prime).filter (fun q => keep p q),
          ((siftCount (multSet A (p * q)) q : ℝ) -
            scale * (siftCount (multSet B (p * q)) q : ℝ))| ≤ err2)
    (hmain : err0 + err1 + err2 <
      scale * ((siftCount B z : ℝ) - harmanTwoStepLoss B v w z keep)) :
    0 < siftCount A z := by
  refine harman_comparison_pos
    (L_A := harmanTwoStepLower A v w z keep)
    (L_B := harmanTwoStepLower B v w z keep)
    (scale := scale) (err := err0 + err1 + err2)
    (harman_two_step_lower A hvw hwz keep) ?_ ?_
  · exact le_trans (harmanTwoStepLower_diff_le A B v w z scale keep) (by linarith)
  · rwa [harmanTwoStepLower_eq_sub_loss B hvw hwz keep]

/-- Any prime `p ≥ v` is coprime to `P(v)`. -/
lemma coprime_primorialBelow_of_prime_ge {p v : ℕ} (hp : p.Prime) (hpv : v ≤ p) :
    Nat.Coprime p (primorialBelow v) := by
  rw [coprime_primorialBelow_iff]
  intro q hqv hq hdvd
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
  · exact hq.ne_one rfl
  · omega

/-- Type I interval sieve approximation on a prime-multiple subsequence `A_p` with
`Nat.Coprime p (primorialBelow v)`. -/
theorem sieve_sum_multSet_Ico_approx {x y p : ℕ} (hxy : x ≤ y) (hp : 0 < p) (v : ℕ)
    (hcop : Nat.Coprime p (primorialBelow v)) (lam : ℕ → ℝ) :
    |∑ d ∈ (primorialBelow v).divisors,
        lam d * (multSet (multSet (Finset.Ico x y) p) d).card -
      (((y - x : ℕ) : ℝ) / (p : ℝ)) *
        ∑ d ∈ (primorialBelow v).divisors, lam d / (d : ℝ)| ≤
      ∑ d ∈ (primorialBelow v).divisors, |lam d| := by
  have hmain :
      (((y - x : ℕ) : ℝ) / (p : ℝ)) *
        ∑ d ∈ (primorialBelow v).divisors, lam d / (d : ℝ) =
      ∑ d ∈ (primorialBelow v).divisors,
        lam d * (((y - x : ℕ) : ℝ) / ((p * d : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ (primorialBelow v).divisors,
          (lam d * (multSet (multSet (Finset.Ico x y) p) d).card -
            lam d * (((y - x : ℕ) : ℝ) / ((p * d : ℕ) : ℝ)))|
      ≤ ∑ d ∈ (primorialBelow v).divisors,
          |lam d * (multSet (multSet (Finset.Ico x y) p) d).card -
            lam d * (((y - x : ℕ) : ℝ) / ((p * d : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ (primorialBelow v).divisors, |lam d| := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hcop_d : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
        rw [multSet_multSet (Finset.Ico x y) hcop_d, ← mul_sub, abs_mul]
        have herr := card_multSet_Ico_error hxy (Nat.mul_pos hp (Nat.pos_of_mem_divisors hd))
        calc |lam d| * |((multSet (Finset.Ico x y) (p * d)).card : ℝ) -
                ((y - x : ℕ) : ℝ) / ((p * d : ℕ) : ℝ)|
            ≤ |lam d| * 1 := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
          _ = |lam d| := mul_one _

/-- Brun pure sieve main-term factor `∑_{d ∣ P(z)} brunWeight r d / d`. -/
noncomputable def brunMainFactor (r z : ℕ) : ℝ :=
  ∑ d ∈ (primorialBelow z).divisors, brunWeight r d / (d : ℝ)

/-- Brun pure sieve Type I error budget `∑_{d ∣ P(z)} |brunWeight r d|`. -/
noncomputable def brunErrorSum (r z : ℕ) : ℝ :=
  ∑ d ∈ (primorialBelow z).divisors, |brunWeight r d|

lemma brunErrorSum_mono {r1 r2 : ℕ} (h : r1 ≤ r2) (z : ℕ) :
    brunErrorSum r1 z ≤ brunErrorSum r2 z := by
  unfold brunErrorSum brunWeight
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases h1 : d.primeFactors.card ≤ r1
  · have h2 : d.primeFactors.card ≤ r2 := le_trans h1 h
    simp [h1, h2]
  · simp only [h1, ↓reduceIte, abs_zero]
    exact abs_nonneg _

/-- Brun pure sieve lower bound for an interval `[x, y)`. -/
theorem brun_pure_interval_lower {x y : ℕ} (hxy : x ≤ y) (z k : ℕ) :
    ((y - x : ℕ) : ℝ) * brunMainFactor (2 * k + 1) z - brunErrorSum (2 * k + 1) z ≤
      (siftCount (Finset.Ico x y) z : ℝ) := by
  have hlow := brun_pure_lower (Finset.Ico x y) z k
  have herr := sieve_sum_interval_approx hxy z (brunWeight (2 * k + 1))
  have h1 := (abs_sub_le_iff.mp herr).2
  unfold brunMainFactor brunErrorSum
  linarith

/-- Brun pure sieve upper bound for an interval `[x, y)`. -/
theorem brun_pure_interval_upper {x y : ℕ} (hxy : x ≤ y) (z k : ℕ) :
    (siftCount (Finset.Ico x y) z : ℝ) ≤
      ((y - x : ℕ) : ℝ) * brunMainFactor (2 * k) z + brunErrorSum (2 * k) z := by
  have hup := brun_pure_upper (Finset.Ico x y) z k
  have herr := sieve_sum_interval_approx hxy z (brunWeight (2 * k))
  have h1 := (abs_sub_le_iff.mp herr).1
  unfold brunMainFactor brunErrorSum
  linarith

/-- Brun pure sieve short-vs-long interval discrepancy bound for `S(A, z) - scale * S(B, z)`
with `scale = |A| / |B|`. -/
theorem brun_pure_interval_discrepancy {xA yA xB yB : ℕ}
    (hA : xA ≤ yA) (hB : xB < yB) (z k : ℕ) :
    let scale : ℝ := ((yA - xA : ℕ) : ℝ) / ((yB - xB : ℕ) : ℝ)
    |(siftCount (Finset.Ico xA yA) z : ℝ) - scale * (siftCount (Finset.Ico xB yB) z : ℝ)| ≤
      ((yA - xA : ℕ) : ℝ) * (brunMainFactor (2 * k) z - brunMainFactor (2 * k + 1) z) +
        (1 + scale) * brunErrorSum (2 * k + 1) z := by
  intro scale
  have hBlen : (0 : ℝ) < ((yB - xB : ℕ) : ℝ) := by
    have : 0 < yB - xB := by omega
    exact_mod_cast this
  have hscale_nonneg : 0 ≤ scale := div_nonneg (Nat.cast_nonneg _) hBlen.le
  have hscale_mul : scale * ((yB - xB : ℕ) : ℝ) = ((yA - xA : ℕ) : ℝ) :=
    div_mul_cancel₀ _ hBlen.ne'
  have hAlow := brun_pure_interval_lower hA z k
  have hAup := brun_pure_interval_upper hA z k
  have hBlow := brun_pure_interval_lower hB.le z k
  have hBup := brun_pure_interval_upper hB.le z k
  have hE : brunErrorSum (2 * k) z ≤ brunErrorSum (2 * k + 1) z :=
    brunErrorSum_mono (by omega) z
  have hBlow_s := mul_le_mul_of_nonneg_left hBlow hscale_nonneg
  have hBup_s := mul_le_mul_of_nonneg_left hBup hscale_nonneg
  have hE_s := mul_le_mul_of_nonneg_left hE hscale_nonneg
  have hBlow_s' : ((yA - xA : ℕ) : ℝ) * brunMainFactor (2 * k + 1) z -
      scale * brunErrorSum (2 * k + 1) z ≤ scale * (siftCount (Finset.Ico xB yB) z : ℝ) := by
    calc _ = scale * (((yB - xB : ℕ) : ℝ) * brunMainFactor (2 * k + 1) z -
              brunErrorSum (2 * k + 1) z) := by rw [mul_sub, ← mul_assoc, hscale_mul]
      _ ≤ _ := hBlow_s
  have hBup_s' : scale * (siftCount (Finset.Ico xB yB) z : ℝ) ≤
      ((yA - xA : ℕ) : ℝ) * brunMainFactor (2 * k) z + scale * brunErrorSum (2 * k) z := by
    calc _ ≤ scale * (((yB - xB : ℕ) : ℝ) * brunMainFactor (2 * k) z +
              brunErrorSum (2 * k) z) := hBup_s
      _ = _ := by rw [mul_add, ← mul_assoc, hscale_mul]
  rw [abs_le]
  constructor <;> linarith

/-- Brun pure sieve short-vs-long interval discrepancy on prime-multiple subsequences
`A_p` vs `B_p` whenever `Nat.Coprime p (primorialBelow v)`. -/
theorem brun_pure_multSet_interval_discrepancy {xA yA xB yB p : ℕ}
    (hA : xA ≤ yA) (hB : xB < yB) (hp : 0 < p) (v k : ℕ)
    (hcop : Nat.Coprime p (primorialBelow v)) :
    let scale : ℝ := ((yA - xA : ℕ) : ℝ) / ((yB - xB : ℕ) : ℝ)
    |(siftCount (multSet (Finset.Ico xA yA) p) v : ℝ) -
        scale * (siftCount (multSet (Finset.Ico xB yB) p) v : ℝ)| ≤
      (((yA - xA : ℕ) : ℝ) / (p : ℝ)) *
        (brunMainFactor (2 * k) v - brunMainFactor (2 * k + 1) v) +
        (1 + scale) * brunErrorSum (2 * k + 1) v := by
  intro scale
  have hBlen : (0 : ℝ) < ((yB - xB : ℕ) : ℝ) := by
    have : 0 < yB - xB := by omega
    exact_mod_cast this
  have hscale_nonneg : 0 ≤ scale := div_nonneg (Nat.cast_nonneg _) hBlen.le
  have hscale_mul : scale * (((yB - xB : ℕ) : ℝ) / (p : ℝ)) = ((yA - xA : ℕ) : ℝ) / (p : ℝ) := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ hBlen.ne']
  have hAlow : (((yA - xA : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k + 1) v -
      brunErrorSum (2 * k + 1) v ≤ (siftCount (multSet (Finset.Ico xA yA) p) v : ℝ) := by
    have hl := brun_pure_lower (multSet (Finset.Ico xA yA) p) v k
    have he := (abs_sub_le_iff.mp (sieve_sum_multSet_Ico_approx hA hp v hcop (brunWeight (2 * k + 1)))).2
    unfold brunMainFactor brunErrorSum
    linarith
  have hAup : (siftCount (multSet (Finset.Ico xA yA) p) v : ℝ) ≤
      (((yA - xA : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k) v + brunErrorSum (2 * k) v := by
    have hu := brun_pure_upper (multSet (Finset.Ico xA yA) p) v k
    have he := (abs_sub_le_iff.mp (sieve_sum_multSet_Ico_approx hA hp v hcop (brunWeight (2 * k)))).1
    unfold brunMainFactor brunErrorSum
    linarith
  have hBlow : (((yB - xB : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k + 1) v -
      brunErrorSum (2 * k + 1) v ≤ (siftCount (multSet (Finset.Ico xB yB) p) v : ℝ) := by
    have hl := brun_pure_lower (multSet (Finset.Ico xB yB) p) v k
    have he := (abs_sub_le_iff.mp (sieve_sum_multSet_Ico_approx hB.le hp v hcop (brunWeight (2 * k + 1)))).2
    unfold brunMainFactor brunErrorSum
    linarith
  have hBup : (siftCount (multSet (Finset.Ico xB yB) p) v : ℝ) ≤
      (((yB - xB : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k) v + brunErrorSum (2 * k) v := by
    have hu := brun_pure_upper (multSet (Finset.Ico xB yB) p) v k
    have he := (abs_sub_le_iff.mp (sieve_sum_multSet_Ico_approx hB.le hp v hcop (brunWeight (2 * k)))).1
    unfold brunMainFactor brunErrorSum
    linarith
  have hE : brunErrorSum (2 * k) v ≤ brunErrorSum (2 * k + 1) v :=
    brunErrorSum_mono (by omega) v
  have hE_s := mul_le_mul_of_nonneg_left hE hscale_nonneg
  have hBlow_s' : (((yA - xA : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k + 1) v -
      scale * brunErrorSum (2 * k + 1) v ≤
      scale * (siftCount (multSet (Finset.Ico xB yB) p) v : ℝ) := by
    calc _ = scale * ((((yB - xB : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k + 1) v -
              brunErrorSum (2 * k + 1) v) := by rw [mul_sub, ← mul_assoc, hscale_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBlow hscale_nonneg
  have hBup_s' : scale * (siftCount (multSet (Finset.Ico xB yB) p) v : ℝ) ≤
      (((yA - xA : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k) v +
      scale * brunErrorSum (2 * k) v := by
    calc _ ≤ scale * ((((yB - xB : ℕ) : ℝ) / (p : ℝ)) * brunMainFactor (2 * k) v +
              brunErrorSum (2 * k) v) := mul_le_mul_of_nonneg_left hBup hscale_nonneg
      _ = _ := by rw [mul_add, ← mul_assoc, hscale_mul]
  rw [abs_le]
  constructor <;> linarith

/-- Core analytic/sieve input (Baker-Harman-Pintz 2001): the Harman sieve lower bound
yields a positive count of `sqrt(y)`-rough integers in `[x, x + ceil(C x^0.525))`. -/
theorem bhp_sift_lower : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    let y := x + ⌈C * (x : ℝ) ^ (0.525 : ℝ)⌉₊
    0 < siftCount (Finset.Ico x y) (Nat.sqrt y + 1) := by
  sorry

/-- Short intervals of length `C x^0.525` contain primes, derived from `bhp_sift_lower`. -/
theorem bhp_interval : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ x ≤ q ∧ (q : ℝ) ≤ x + C * (x : ℝ) ^ (0.525 : ℝ) := by
  obtain ⟨C, hC, hsift⟩ := bhp_sift_lower
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsift, eventually_ge_atTop (2 : ℕ)] with x hx hx2
  set m := ⌈C * (x : ℝ) ^ (0.525 : ℝ)⌉₊
  set y := x + m
  have hyz : y ≤ (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := (Nat.lt_succ_sqrt y).le
  obtain ⟨q, hqI, hqp⟩ := exists_prime_of_siftCount_pos hx2 hyz hx
  obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hqI
  refine ⟨q, hqp, hq1, ?_⟩
  have hq_le : q + 1 ≤ x + m := hq2
  have hq_real : (q : ℝ) + 1 ≤ (x : ℝ) + (m : ℝ) := by exact_mod_cast hq_le
  have hm_lt : (m : ℝ) < C * (x : ℝ) ^ (0.525 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  linarith

/-- Glue: a prime in every interval of length C x^0.525 gives the gap bound. -/
theorem glue (C : ℝ) (hC : 0 < C) (hx : ∀ᶠ x : ℕ in atTop,
    ∃ q : ℕ, q.Prime ∧ x ≤ q ∧ (q : ℝ) ≤ x + C * (x : ℝ) ^ (0.525 : ℝ)) :
    (fun n : ℕ => (primeGap n : ℝ)) =O[atTop]
      (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) ^ (0.525 : ℝ)) := by
  let p := Nat.nth Nat.Prime
  have mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ind : Tendsto (fun n => p n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (p n)) mono.tendsto_atTop
  refine isBigO_iff.mpr ⟨1 + 2 * C, ?_⟩
  filter_upwards [ind.eventually hx] with n hn
  obtain ⟨q, hqp, hq1, hq2⟩ := hn
  have hnq : p (n + 1) ≤ q := by
    by_contra! hlt
    have : q ≤ p n := Nat.le_nth_of_lt_nth_succ hlt hqp
    omega
  have pp : 1 ≤ (p n : ℝ) := by exact_mod_cast (Nat.prime_nth_prime n).one_le
  have pp' := Real.one_le_rpow pp (by norm_num : (0:ℝ) ≤ 0.525)
  have pb : ((p n : ℝ) + 1) ^ (0.525 : ℝ) ≤ 2 * (p n : ℝ) ^ (0.525 : ℝ) := calc
    _ ≤ (2 * (p n : ℝ)) ^ (0.525 : ℝ) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ = 2 ^ (0.525 : ℝ) * (p n : ℝ) ^ (0.525 : ℝ) := mul_rpow (by norm_num) (Nat.cast_nonneg _)
    _ ≤ _ := by gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hle : p n ≤ p (n + 1) := mono.monotone (Nat.le_succ n)
  have gp : (primeGap n : ℝ) = (p (n + 1) : ℝ) - p n := by
    change ((p (n + 1) - p n : ℕ) : ℝ) = _
    push_cast [hle]; ring
  have hq2' : (q : ℝ) ≤ (p n : ℝ) + 1 + C * ((p n : ℝ) + 1) ^ (0.525 : ℝ) := by
    simpa using hq2
  have hnq' : (p (n + 1) : ℝ) ≤ q := by exact_mod_cast hnq
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
  change (primeGap n : ℝ) ≤ (1 + 2 * C) * (p n : ℝ) ^ (0.525 : ℝ)
  rw [gp]
  nlinarith [mul_le_mul_of_nonneg_left pb hC.le]

end OMA.BHP

theorem OMA.solution : type_of% @CramerConjecture.cramer_conjecture.variants.baker_harman_pintz := by
  obtain ⟨C, hC, h⟩ := OMA.BHP.bhp_interval
  exact OMA.BHP.glue C hC h
