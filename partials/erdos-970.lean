import OMAStatements.S_erdos_970

-- Problem: Erdős Problem 970
-- Upstream: formal-conjectures statements/erdos-970.lean:0 (declaration OMA.S_erdos_970.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- CREDIT: the shape of the core statement below (IsJacobsthalBound, JacobsthalQuadratic) follows
-- openai/math (authors OpenAI, license Apache-2.0, https://github.com/openai/math, commit 3344da5),
-- file lean/ComparatorChallenges/Jacobsthal.lean, paper: A quadratic bound for Jacobsthals
-- function (September 25, 2026). Only the two definitions are adapted; no proof code is copied.
--
-- CREDIT (copied block, marked below): openai/math, same commit and license, file
-- lean/OAI/NumberTheory/Jacobsthal/Conclusions/JacobsthalFinite.lean (finite-range reduction).
--
-- CREDIT (statement adapted, own proof): openai/math, same commit and license, file
-- lean/OAI/NumberTheory/Jacobsthal/Primes/LargePrimeDeletion.lean (large prime deletion step).
--
-- STATUS: partial. The glue (target_of_quadratic), the finite-range reduction, the large prime
-- deletion step and the pullback of deleted survivors to a shorter run are complete; the single
-- open core is OMA970.core_sieve: a lower and an upper bound for sifted runs, for all large k.

namespace OMA970

/-- Every run of m consecutive integers contains one coprime to n, for all n with at most k
distinct prime factors (openai/math comparator definition). -/
def IsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

/-- Quadratic Jacobsthal bound (openai/math comparator definition). -/
def JacobsthalQuadratic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2

/-- Glue: the comparator form of the quadratic bound implies the competition target. -/
theorem target_of_quadratic (h : JacobsthalQuadratic) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ x : ℤ, ∃ y : ℤ, x ≤ y ∧ (y : ℝ) < x + C * (k : ℝ) ^ 2 ∧ Int.gcd y n = 1 := by
  obtain ⟨C, _, hC⟩ := h
  refine ⟨C, fun k hk n hn hcard x => ?_⟩
  obtain ⟨m, hm, hmC⟩ := hC k (by omega)
  obtain ⟨i, him, hcop⟩ := hm n hn hcard x
  refine ⟨x + (i : ℤ), by omega, ?_, ?_⟩
  · have h1 : (i : ℝ) < (m : ℝ) := by exact_mod_cast him
    push_cast
    linarith
  · have h2 : Int.gcd (x + (i : ℤ)) (n : ℤ) = Nat.gcd (x + (i : ℤ)).natAbs n := by
      rfl
    rw [h2]
    exact hcop

/-- Converse glue: the competition target implies the comparator form (so the two statements
are equivalent and the core below is not stronger than the target). -/
theorem quadratic_of_target
    (h : ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ x : ℤ, ∃ y : ℤ, x ≤ y ∧ (y : ℝ) < x + C * (k : ℝ) ^ 2 ∧ Int.gcd y n = 1) :
    JacobsthalQuadratic := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + 1, by positivity, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hCk : C * (k : ℝ) ^ 2 ≤ max C 0 * (k : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hpos : (0 : ℝ) ≤ max C 0 * (k : ℝ) ^ 2 :=
    mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨⌈max C 0 * (k : ℝ) ^ 2⌉₊, ?_, ?_⟩
  · intro n hn hcard a
    obtain ⟨y, hxy, hylt, hgcd⟩ := hC k hk n hn hcard a
    have hya : ((y - a).toNat : ℤ) = y - a := Int.toNat_of_nonneg (by omega)
    refine ⟨(y - a).toNat, ?_, ?_⟩
    · have h3 : (((y - a).toNat : ℕ) : ℝ) = (y : ℝ) - (a : ℝ) := by
        have h6 : (((y - a).toNat : ℤ) : ℝ) = ((y - a : ℤ) : ℝ) := by rw [hya]
        push_cast at h6
        exact h6
      rw [Nat.lt_ceil, h3]
      linarith
    · have h5 : a + ((y - a).toNat : ℤ) = y := by rw [hya]; ring
      rw [h5]
      have h2 : Int.gcd y (n : ℤ) = Nat.gcd y.natAbs n := by
        rfl
      rw [h2] at hgcd
      exact hgcd
  · have h7 : ((⌈max C 0 * (k : ℝ) ^ 2⌉₊ : ℕ) : ℝ) < max C 0 * (k : ℝ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one hpos
    nlinarith

-- ---------------------------------------------------------------------------------------------
-- The block below (exists_offset_one ... quadratic_iff_eventually_quadratic) is copied, with only
-- namespace prefixes changed (and dite_eq_left replaced by dif_pos), from openai/math (authors OpenAI, license Apache-2.0, commit 3344da5),
-- file lean/OAI/NumberTheory/Jacobsthal/Conclusions/JacobsthalFinite.lean. It gives the elementary
-- bound h(k) <= (k+1) * (k+1)! and reduces the quadratic bound to all sufficiently large k.
-- ---------------------------------------------------------------------------------------------

theorem exists_offset_one (M : ℕ) (hM : 0 < M) (a : ℤ) :
    ∃ r : ℕ, r < M ∧ (M : ℤ) ∣ a + r - 1 := by
  let z : ℤ := (1 - a) % M
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (ne_of_gt hMz)
  have hzM : z < M := Int.emod_lt_of_pos _ hMz
  refine ⟨z.toNat, ?_, ?_⟩
  · exact_mod_cast (show (z.toNat : ℤ) < M by simpa only [Int.toNat_of_nonneg hz0] using hzM)
  · refine ⟨-((1 - a) / M), ?_⟩
    rw [Int.toNat_of_nonneg hz0]
    dsimp [z]
    rw [Int.emod_def]
    ring

theorem prime_not_dvd_of_dvd_step {p M : ℕ} (hp : p.Prime)
    (hpM : p ∣ M) {b : ℤ} (hb : (M : ℤ) ∣ b - 1) :
    ¬ (p : ℤ) ∣ b := by
  intro hpb
  have hd : (p : ℤ) ∣ b - 1 :=
    (Int.natCast_dvd_natCast.mpr hpM).trans hb
  have hone : (p : ℤ) ∣ 1 := by
    have := dvd_sub hpb hd
    simpa using this
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))

theorem progression_prime_hit_unique {k p M : ℕ} (hp : p.Prime)
    (hkp : k < p) (hpM : ¬ p ∣ M) (b : ℤ)
    {j l : ℕ} (hj : j ≤ k) (hl : l ≤ k)
    (hpj : (p : ℤ) ∣ b + M * j) (hpl : (p : ℤ) ∣ b + M * l) :
    j = l := by
  wlog hjl : j ≤ l generalizing j l
  · exact (this hl hj hpl hpj (by omega)).symm
  have hd : (p : ℤ) ∣ (M * (l - j) : ℕ) := by
    have hd' : (p : ℤ) ∣ (b + M * l) - (b + M * j) := dvd_sub hpl hpj
    have heq : ((M * (l - j) : ℕ) : ℤ) = (b + M * l) - (b + M * j) := by
      push_cast [Nat.cast_sub hjl]; ring
    rw [heq]
    exact hd'
  have hdiff : p ∣ l - j :=
    (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hd)).resolve_left hpM
  have hlt : l - j < p := lt_of_le_of_lt (Nat.sub_le l j) (lt_of_le_of_lt hl hkp)
  have hz := Nat.eq_zero_of_dvd_of_lt hdiff hlt
  omega

theorem exists_coprime_progression (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k) (b : ℤ)
    (hb : ((k + 1).factorial : ℤ) ∣ b - 1) :
    ∃ j : ℕ, j ≤ k ∧ (b + (k + 1).factorial * j).natAbs.Coprime n := by
  classical
  by_contra hnone
  have hbad : ∀ j : ℕ, j ∈ Finset.range (k + 1) →
      ∃ p : ℕ, p ∈ n.primeFactors ∧
        (p : ℤ) ∣ b + (k + 1).factorial * j := by
    intro j hj
    have hnc : ¬ (b + (k + 1).factorial * j).natAbs.Coprime n := by
      intro hc
      exact hnone ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hc⟩
    obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, ne_of_gt hn⟩,
      Int.natCast_dvd.mpr hpd⟩
  choose f hfmem hfdvd using hbad
  let F : ℕ → ℕ := fun j => if hj : j ∈ Finset.range (k + 1) then f j hj else 0
  have hFmem : ∀ j ∈ Finset.range (k + 1), F j ∈ n.primeFactors := by
    intro j hj
    simpa only [F, dif_pos hj] using hfmem j hj
  have hFdvd : ∀ j ∈ Finset.range (k + 1),
      (F j : ℤ) ∣ b + (k + 1).factorial * j := by
    intro j hj
    simpa only [F, dif_pos hj] using hfdvd j hj
  have hinj : Set.InjOn F (Finset.range (k + 1) : Set ℕ) := by
    intro j hj l hl heq
    have hp := (Nat.mem_primeFactors.mp (hFmem j hj)).1
    have hpj := hFdvd j hj
    have hpl := hFdvd l hl
    rw [← heq] at hpl
    have hpM : ¬ F j ∣ (k + 1).factorial := by
      intro hpM
      have hbase : (F j : ℤ) ∣ b := by
        have hmul : (F j : ℤ) ∣ (k + 1).factorial * j :=
          dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpM) _
        simpa using dvd_sub hpj hmul
      exact prime_not_dvd_of_dvd_step hp hpM hb hbase
    have hlarge : k < F j := by
      have := not_le.mp (fun hle => hpM (Nat.dvd_factorial hp.pos hle))
      omega
    exact progression_prime_hit_unique hp hlarge hpM b
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hpj hpl
  have hcount := Finset.card_le_card_of_injOn F hFmem hinj
  simp only [Finset.card_range] at hcount
  omega

theorem factorial_isJacobsthalBound (k : ℕ) :
    IsJacobsthalBound k ((k + 1) * (k + 1).factorial) := by
  intro n hn hcard a
  obtain ⟨r, hr, hres⟩ := exists_offset_one (k + 1).factorial (Nat.factorial_pos _) a
  obtain ⟨j, hj, hcop⟩ := exists_coprime_progression k n hn hcard (a + r) hres
  refine ⟨r + (k + 1).factorial * j, ?_, ?_⟩
  · have hmul := Nat.mul_le_mul_left (k + 1).factorial hj
    nlinarith
  · simpa only [Nat.cast_add, Nat.cast_mul, add_assoc] using hcop

theorem exists_isJacobsthalBound (k : ℕ) :
    ∃ m : ℕ, IsJacobsthalBound k m :=
  ⟨(k + 1) * (k + 1).factorial, factorial_isJacobsthalBound k⟩

theorem quadratic_of_eventually_quadratic
    (hlarge : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2) :
    JacobsthalQuadratic := by
  obtain ⟨C, hC, K, hK⟩ := hlarge
  let D : ℝ := max C (((K + 1) * (K + 1).factorial : ℕ) : ℝ)
  have hCD : C ≤ D := le_max_left _ _
  have hD : 0 < D := lt_of_lt_of_le hC hCD
  refine ⟨D, hD, ?_⟩
  intro k hk
  by_cases hKk : K ≤ k
  · obtain ⟨m, hm, hbound⟩ := hK k hKk hk
    exact ⟨m, hm, hbound.trans (mul_le_mul_of_nonneg_right hCD (sq_nonneg _))⟩
  · refine ⟨(k + 1) * (k + 1).factorial, factorial_isJacobsthalBound k, ?_⟩
    have hsmall : k + 1 ≤ K + 1 := by omega
    have hfac : (k + 1) * (k + 1).factorial ≤ (K + 1) * (K + 1).factorial :=
      Nat.mul_le_mul hsmall (Nat.factorial_le hsmall)
    have hfacR : (((k + 1) * (k + 1).factorial : ℕ) : ℝ) ≤
        (((K + 1) * (K + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hfac
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    calc
      (((k + 1) * (k + 1).factorial : ℕ) : ℝ) ≤
          (((K + 1) * (K + 1).factorial : ℕ) : ℝ) := hfacR
      _ ≤ D := le_max_right _ _
      _ ≤ D * (k : ℝ) ^ 2 := by nlinarith

theorem quadratic_iff_eventually_quadratic :
    JacobsthalQuadratic ↔
      ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
        ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2 := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    exact ⟨C, hC, 0, fun k _ hk => hbound k hk⟩
  · exact quadratic_of_eventually_quadratic

-- ---------------------------------------------------------------------------------------------
-- Large prime deletion. Statement adapted from openai/math (same commit and license), file
-- lean/OAI/NumberTheory/Jacobsthal/Primes/LargePrimeDeletion.lean
-- (isJacobsthalBound_of_cutoff_estimates); the definitions (integer residues) and the proof
-- below are our own.
-- ---------------------------------------------------------------------------------------------

open Classical in
/-- Offsets i < Y that avoid the residue class r p modulo every prime p ≤ z. -/
noncomputable def survivors (Y z : ℕ) (r : ℕ → ℤ) : Finset ℕ :=
  (Finset.range Y).filter (fun i => ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p : ℤ) ∣ (i : ℤ) - r p)

theorem mem_survivors {Y z : ℕ} {r : ℕ → ℤ} {i : ℕ} :
    i ∈ survivors Y z r ↔
      i < Y ∧ ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p : ℤ) ∣ (i : ℤ) - r p := by
  classical
  simp only [survivors, Finset.mem_filter, Finset.mem_range]

open Classical in
/-- Survivors lying in the residue class r q modulo q. -/
noncomputable def deleted (Y z : ℕ) (r : ℕ → ℤ) (q : ℕ) : Finset ℕ :=
  (survivors Y z r).filter (fun i => (q : ℤ) ∣ (i : ℤ) - r q)

theorem mem_deleted {Y z : ℕ} {r : ℕ → ℤ} {q i : ℕ} :
    i ∈ deleted Y z r q ↔ i ∈ survivors Y z r ∧ (q : ℤ) ∣ (i : ℤ) - r q := by
  unfold deleted
  rw [Finset.mem_filter]

/-- If, uniformly in the residue classes, the small-prime sieve leaves at least S survivors
below Y and every prime q > z deletes at most R of them, and k * R < S, then every run of Y
consecutive integers contains one coprime to n whenever n has at most k prime factors. -/
theorem isJacobsthalBound_of_sieve (Y z k : ℕ) {S R : ℝ} (hR : 0 ≤ R)
    (hlower : ∀ r : ℕ → ℤ, S ≤ ((survivors Y z r).card : ℝ))
    (hupper : ∀ (r : ℕ → ℤ) (q : ℕ), q.Prime → z < q → ((deleted Y z r q).card : ℝ) ≤ R)
    (hbudget : (k : ℝ) * R < S) :
    IsJacobsthalBound k Y := by
  intro n hn hcard a
  classical
  by_contra hnone
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℤ, ∀ p, r p = -a := ⟨fun _ => -a, fun _ => rfl⟩
  have hdvd : ∀ (p i : ℕ), (p : ℤ) ∣ a + i → (p : ℤ) ∣ (i : ℤ) - r p := by
    intro p i h
    have h2 : (i : ℤ) - r p = a + i := by rw [hr p]; ring
    rw [h2]; exact h
  have hcover : survivors Y z r ⊆
      (n.primeFactors.filter (fun q => z < q)).biUnion (fun q => deleted Y z r q) := by
    intro i hi
    obtain ⟨hiY, hismall⟩ := mem_survivors.mp hi
    have hnc : ¬ (a + (i : ℤ)).natAbs.Coprime n := fun hc => hnone ⟨i, hiY, hc⟩
    obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpdi : (p : ℤ) ∣ (i : ℤ) - r p := hdvd p i (Int.natCast_dvd.mpr hpd)
    have hzp : z < p := by
      by_contra hle
      exact hismall p hp (not_lt.mp hle) hpdi
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hzp⟩
    · exact mem_deleted.mpr ⟨hi, hpdi⟩
  have hcard1 : ((survivors Y z r).card : ℝ) ≤
      ∑ q ∈ n.primeFactors.filter (fun q => z < q), ((deleted Y z r q).card : ℝ) := by
    have h := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast h
  have hsum : ∑ q ∈ n.primeFactors.filter (fun q => z < q), ((deleted Y z r q).card : ℝ) ≤
      ∑ _q ∈ n.primeFactors.filter (fun q => z < q), R := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hqn, hqz⟩ := Finset.mem_filter.mp hq
    exact hupper r q (Nat.mem_primeFactors.mp hqn).1 hqz
  have hcnt : ((n.primeFactors.filter (fun q => z < q)).card : ℝ) ≤ (k : ℝ) := by
    have h := (Finset.card_filter_le n.primeFactors (fun q => z < q)).trans hcard
    exact_mod_cast h
  have hfinal : ((survivors Y z r).card : ℝ) ≤ (k : ℝ) * R := by
    calc ((survivors Y z r).card : ℝ)
        ≤ ∑ _q ∈ n.primeFactors.filter (fun q => z < q), R := hcard1.trans hsum
      _ = ((n.primeFactors.filter (fun q => z < q)).card : ℝ) * R := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * R := mul_le_mul_of_nonneg_right hcnt hR
  have hl := hlower r
  linarith

/-- Pullback: the survivors deleted by a prime q > z inject into the survivors of a run of
length Y / (z + 1) + 1 with transformed residues (write i = i0 + q * j, where i0 is the least
deleted survivor, and send i to j). Idea as in openai/math exists_deletion_pullback; own proof. -/
theorem deleted_card_le (Y z : ℕ) (r : ℕ → ℤ) {q : ℕ} (hq : q.Prime) (hzq : z < q) :
    ∃ r2 : ℕ → ℤ, (deleted Y z r q).card ≤ (survivors (Y / (z + 1) + 1) z r2).card := by
  classical
  by_cases hne : (deleted Y z r q).Nonempty
  · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (deleted Y z r q) id hne
    have hkey : ∀ i ∈ deleted Y z r q, i = i0 + q * ((i - i0) / q) := by
      intro i hi
      obtain ⟨-, hiq⟩ := mem_deleted.mp hi
      obtain ⟨-, hi0q⟩ := mem_deleted.mp hi0
      have hle : i0 ≤ i := hmin i hi
      have hdiv : q ∣ i - i0 := by
        have h1 : (q : ℤ) ∣ ((i : ℤ) - r q) - ((i0 : ℤ) - r q) := dvd_sub hiq hi0q
        have h2 : ((i : ℤ) - r q) - ((i0 : ℤ) - r q) = ((i - i0 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; ring
        rw [h2] at h1
        exact Int.natCast_dvd_natCast.mp h1
      have h3 : q * ((i - i0) / q) = i - i0 := Nat.mul_div_cancel' hdiv
      rw [h3]
      omega
    have hmem : ∀ i ∈ deleted Y z r q, (fun i => (i - i0) / q) i ∈
        survivors (Y / (z + 1) + 1) z
          (fun p => Int.gcdA (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ))) := by
      intro i hi
      obtain ⟨his, -⟩ := mem_deleted.mp hi
      obtain ⟨hiY, hismall⟩ := mem_survivors.mp his
      have hk := hkey i hi
      have h3 : (i - i0) / q ≤ Y / (z + 1) :=
        Nat.div_le_div (by omega) (by omega) (by omega)
      refine mem_survivors.mpr ⟨Nat.lt_succ_of_le h3, ?_⟩
      intro p hp hpz hpd
      apply hismall p hp hpz
      have hcop : Int.gcd (q : ℤ) (p : ℤ) = 1 := by
        have h : Nat.gcd q p = 1 := (Nat.coprime_primes hq hp).mpr (by omega)
        exact h
      have hbez := Int.gcd_eq_gcd_ab (q : ℤ) (p : ℤ)
      rw [hcop] at hbez
      push_cast at hbez
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (i - i0) / q = j := ⟨_, rfl⟩
      rw [hj] at hk
      have hi_eq : (i : ℤ) = (i0 : ℤ) + (q : ℤ) * (j : ℤ) := by exact_mod_cast hk
      obtain ⟨t, ht⟩ := hpd
      have ht2 : (j : ℤ) - Int.gcdA (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ)) = (p : ℤ) * t := by
        rw [← hj]; exact ht
      refine ⟨(q : ℤ) * t - Int.gcdB (q : ℤ) (p : ℤ) * (r p - (i0 : ℤ)), ?_⟩
      rw [hi_eq]
      linear_combination (q : ℤ) * ht2 - (r p - (i0 : ℤ)) * hbez
    have hinj : Set.InjOn (fun i => (i - i0) / q) (deleted Y z r q : Set ℕ) := by
      intro i hi i2 hi2 heq
      have h1 := hkey i (Finset.mem_coe.mp hi)
      have h2 := hkey i2 (Finset.mem_coe.mp hi2)
      have heq2 : (i - i0) / q = (i2 - i0) / q := heq
      rw [heq2] at h1
      exact h1.trans h2.symm
    exact ⟨_, Finset.card_le_card_of_injOn _ hmem hinj⟩
  · refine ⟨fun _ => 0, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- OPEN CORE (the only sorry): the two sieve estimates behind the Jacobsthal conjecture
h(k) = O(k^2), for all sufficiently large k. For some Y ≤ C k^2 and a cutoff z: uniformly in the
residue classes, the sieve by the primes up to z leaves at least S survivors below Y (lower
bound sieve) and at most R survivors below Y / (z + 1) + 1 (upper bound sieve), with k * R < S.
Claimed by OpenAI (family 021): in their Lean proof this is hData in
jacobsthal_of_source_root_lower together with SquarefreeHarmonic.cutoffSurvivors_le_uniform_log,
with C = 1, Y = terminalY k, z = terminalCutoff k = floor (k log k), R = deletionBudget Y z
= 255 * (1 + T / log T) for T = Y / (z + 1) + 1; 813 modules deep. -/
theorem core_sieve :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∃ (Y z : ℕ) (S R : ℝ), (Y : ℝ) ≤ C * (k : ℝ) ^ 2 ∧ 0 ≤ R ∧
        (∀ r : ℕ → ℤ, S ≤ ((survivors Y z r).card : ℝ)) ∧
        (∀ r : ℕ → ℤ, ((survivors (Y / (z + 1) + 1) z r).card : ℝ) ≤ R) ∧
        (k : ℝ) * R < S := by
  sorry

/-- The quadratic bound for all sufficiently large k, from the sieve core. -/
theorem core_eventual :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      ∃ m : ℕ, IsJacobsthalBound k m ∧ (m : ℝ) ≤ C * (k : ℝ) ^ 2 := by
  obtain ⟨C, hC, K, hK⟩ := core_sieve
  refine ⟨C, hC, K, fun k hKk hk => ?_⟩
  obtain ⟨Y, z, S, R, hY, hR, hlow, hup, hbud⟩ := hK k hKk hk
  refine ⟨Y, isJacobsthalBound_of_sieve Y z k hR hlow ?_ hbud, hY⟩
  intro r q hq hzq
  obtain ⟨r2, hr2⟩ := deleted_card_le Y z r hq hzq
  have h1 : ((deleted Y z r q).card : ℝ) ≤ ((survivors (Y / (z + 1) + 1) z r2).card : ℝ) := by
    exact_mod_cast hr2
  exact h1.trans (hup r2)

theorem core : JacobsthalQuadratic :=
  quadratic_of_eventually_quadratic core_eventual

end OMA970

theorem OMA.solution : type_of% @OMA.S_erdos_970.main := by
  exact OMA970.target_of_quadratic OMA970.core
