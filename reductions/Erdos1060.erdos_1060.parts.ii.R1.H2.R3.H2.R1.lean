import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3

-- Reduction Erdos1060.erdos_1060.parts.ii.R1.H2.R3.H2.R1
-- Credit: @justinehler

/-
# Reduction `Erdos1060.erdos_1060.parts.ii.R1.H2.R3.H2.R1`

Substantive 2-adic parity-factor obstruction, odd-target square-fiber bijection, and
prime-multiplicity divisor elimination for `Erdos1060.erdos_1060.parts.ii.R1.H2.R3.H2`:

1. **2-adic odd-exponent obstruction**: for every `k > 0` and every odd prime `p` with
   `Odd (k.factorization p)`, `2 ∣ σ 1 (p ^ (k.factorization p))`. Multiplicativity of `σ 1`
   therefore gives for every solution `k * σ 1 k = n` (`0 < n`):
   `k.factorization 2 + (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card ≤ n.factorization 2`.
2. **Exact odd-target square bijection & square-root divisor cap**: when `Odd n`, `n.factorization 2 = 0`
   forces every solution `k` to be a square `k = r ^ 2` with `r ∣ ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)`.
   This establishes an exact cardinality bijection onto square roots `r` with `r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n`,
   and unconditionally eliminates every odd `n` with `∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) ≤ (log n) ^ 2`
   (including all squarefree odd `n`).
3. **Prime-multiplicity divisor cap**: proves `n.divisors.card ≤ 2 ^ (∑ p ∈ n.primeFactors, n.factorization p)`
   for all `n ≠ 0`, unconditionally eliminating all `n` (density 1 of `ℕ`) with `2 ^ Ω(n) ≤ (log n) ^ 2`.
4. **Structural split**:
   - `H1`: remaining odd targets with `∏ (v_p(n) / 2 + 1) > (log n) ^ 2`, restricted to square fibers `r ^ 2 * σ 1 (r ^ 2) = n`;
   - `H2`: remaining even targets with `2 ^ Ω(n) > (log n) ^ 2`, carrying the explicit 2-adic parity constraint on `k`.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3_H2_R1

open Finset Filter
open scoped ArithmeticFunction.sigma BigOperators

-- ============================================================================
-- Section 1: Multiplicativity on pairwise-coprime products and divisor counts
-- ============================================================================

private lemma sigma_prod_of_pairwise_coprime {ι : Type*} (k : ℕ) (s : Finset ι) (g : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j)) :
    σ k (∏ i ∈ s, g i) = ∏ i ∈ s, σ k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (g a) (∏ i ∈ s, g i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_a]
    congr 1
    exact ih fun i hi j hj hij =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

private lemma prime_pow_pairwise_coprime (s : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ s, p.Prime) :
    ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (p ^ e p) (q ^ e q) := by
  intro p hp q hq hpq
  exact (Nat.coprime_primes (hprime p hp) (hprime q hq) |>.mpr hpq).pow (e p) (e q)

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma sigma_eq_prod_primeFactors (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    σ r n = ∏ p ∈ n.primeFactors, σ r (p ^ (n.factorization p)) := by
  conv_lhs => rw [← prod_primeFactors_pow_factorization hn]
  exact sigma_prod_of_pairwise_coprime r n.primeFactors (fun p => p ^ (n.factorization p))
    (prime_pow_pairwise_coprime _ _ fun p hp => Nat.prime_of_mem_primeFactors hp)

private lemma sigma_zero_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 0 (p ^ e) = e + 1 := by
  rw [ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range]

private lemma divisors_card_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply, sigma_eq_prod_primeFactors 0 hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact sigma_zero_prime_pow (Nat.prime_of_mem_primeFactors hp) (n.factorization p)

private lemma add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ']
    omega

private lemma divisors_card_le_two_pow_bigOmega {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ≤ 2 ^ (∑ p ∈ n.primeFactors, n.factorization p) := by
  rw [divisors_card_eq_prod hn, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun p _ => add_one_le_two_pow (n.factorization p)

-- ============================================================================
-- Section 2: 2-adic odd-exponent obstruction for k * σ(k) = n
-- ============================================================================

private lemma two_dvd_sum_pow_odd {p : ℕ} (hp : Odd p) :
    ∀ m : ℕ, 2 ∣ ∑ i ∈ Finset.range (2 * (m + 1)), p ^ i
  | 0 => by
    simp only [mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one]
    rcases hp with ⟨k, rfl⟩
    exact ⟨k + 1, by ring⟩
  | m + 1 => by
    have ih := two_dvd_sum_pow_odd hp m
    have hsplit : 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hpair : p ^ (2 * (m + 1)) + p ^ (2 * (m + 1) + 1) = p ^ (2 * (m + 1)) * (1 + p) := by
      rw [pow_succ]; ring
    rw [hpair]
    rcases hp with ⟨k, rfl⟩
    exact dvd_mul_of_dvd_right ⟨k + 1, by ring⟩ _

private lemma two_dvd_sigma_prime_pow_of_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Odd e) :
    2 ∣ σ 1 (p ^ e) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rcases he with ⟨m, rfl⟩
  have hlen : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [hlen]
  exact two_dvd_sum_pow_odd hp_odd m

private lemma odd_exp_card_le_factorization_two_sigma {k : ℕ} (hk : k ≠ 0) :
    (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card ≤
      (σ 1 k).factorization 2 := by
  let S := k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)
  have hdvd1 : 2 ^ S.card ∣ ∏ p ∈ S, σ 1 (p ^ (k.factorization p)) := by
    have hconst : (∏ _p ∈ S, (2 : ℕ)) = 2 ^ S.card := by simp
    rw [← hconst]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp_pf, hp2, hodd⟩ := Finset.mem_filter.mp hp
    exact two_dvd_sigma_prime_pow_of_odd (Nat.prime_of_mem_primeFactors hp_pf) hp2 hodd
  have hdvd2 : (∏ p ∈ S, σ 1 (p ^ (k.factorization p))) ∣ σ 1 k := by
    rw [sigma_eq_prod_primeFactors 1 hk]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hdvd : 2 ^ S.card ∣ σ 1 k := dvd_trans hdvd1 hdvd2
  have hsig_ne : σ 1 k ≠ 0 := (ArithmeticFunction.sigma_pos 1 k hk).ne'
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hsig_ne).mp hdvd

private lemma two_adic_parity_bound {n k : ℕ} (hn : 0 < n) (heq : k * σ 1 k = n) :
    k.factorization 2 +
      (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card ≤
      n.factorization 2 := by
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at heq
    omega
  have hsig_ne : σ 1 k ≠ 0 := (ArithmeticFunction.sigma_pos 1 k hk_ne).ne'
  have hfac : n.factorization 2 = k.factorization 2 + (σ 1 k).factorization 2 := by
    rw [← heq, Nat.factorization_mul hk_ne hsig_ne, Finsupp.add_apply]
  have hle := odd_exp_card_le_factorization_two_sigma hk_ne
  omega

-- ============================================================================
-- Section 3: Exact odd-target square bijection and square-root divisor cap
-- ============================================================================

private lemma exists_sq_of_odd_mul_sigma {n k : ℕ} (hn : 0 < n) (hodd : Odd n)
    (heq : k * σ 1 k = n) : ∃ r : ℕ, r ^ 2 = k := by
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at heq
    omega
  have hn2 : n.factorization 2 = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd ?_
    rintro ⟨t, ht⟩
    rcases hodd with ⟨m, rfl⟩
    omega
  have hbound := two_adic_parity_bound hn heq
  rw [hn2] at hbound
  have hk2 : k.factorization 2 = 0 := by omega
  have hcard0 : (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card = 0 := by
    omega
  have heven_exp : ∀ p ∈ k.primeFactors, Even (k.factorization p) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      rw [hk2]
      exact ⟨0, rfl⟩
    · by_contra hnot
      have hodd_p : Odd (k.factorization p) := Nat.not_even_iff_odd.mp hnot
      have hmem : p ∈ k.primeFactors.filter fun q => q ≠ 2 ∧ Odd (k.factorization q) :=
        Finset.mem_filter.mpr ⟨hp, hp2, hodd_p⟩
      have hpos : 0 < (k.primeFactors.filter fun q => q ≠ 2 ∧ Odd (k.factorization q)).card :=
        Finset.card_pos.mpr ⟨p, hmem⟩
      omega
  refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_rhs => rw [← prod_primeFactors_pow_factorization hk_ne]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  congr 1
  rcases heven_exp p hp with ⟨m, hm⟩
  omega

private lemma odd_fiber_card_eq_sq_card {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card =
      (n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n).card := by
  symm
  refine Finset.card_bij (fun r _ => r ^ 2) ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, hsq, heq⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨σ 1 (r ^ 2), heq.symm⟩, hn.ne'⟩, hsq, heq⟩
  · intro a _ b _ hab
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hab
  · intro k hk
    obtain ⟨_, hkle, heq⟩ := Finset.mem_filter.mp hk
    obtain ⟨r, rfl⟩ := exists_sq_of_odd_mul_sigma hn hodd heq
    have hr_dvd : r ∣ n := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) ⟨σ 1 (r ^ 2), heq.symm⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, hn.ne'⟩, hkle, heq⟩, rfl⟩

private lemma prod_primeFactors_div_two_ne_zero (n : ℕ) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma factorization_prod_primeFactors_div_two (n q : ℕ) :
    (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)).factorization q = n.factorization q / 2 := by
  classical
  have hne : ∀ p ∈ n.primeFactors, p ^ (n.factorization p / 2) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ p ∈ n.primeFactors,
      (p ^ (n.factorization p / 2)).factorization q =
        if p = q then n.factorization p / 2 else 0 := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp_prime.factorization,
      Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · have h0 : n.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hq
    simp [h0]

private lemma odd_sq_fiber_card_le_half_divisors {n : ℕ} (hn : 0 < n) :
    (n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n).card ≤
      ∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) := by
  let M : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hM_ne : M ≠ 0 := prod_primeFactors_div_two_ne_zero n
  have hsub : (n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n) ⊆ M.divisors := by
    intro r hr
    obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp hr
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at heq
      simp at heq
      omega
    have hr2_dvd : r ^ 2 ∣ n := ⟨σ 1 (r ^ 2), heq.symm⟩
    have hr_dvd_M : r ∣ M := by
      rw [← Nat.factorization_le_iff_dvd hr_ne hM_ne]
      intro q
      have hle2 : (r ^ 2).factorization q ≤ n.factorization q :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr_ne) hn.ne').mpr hr2_dvd q
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle2
      rw [factorization_prod_primeFactors_div_two n q]
      omega
    exact Nat.mem_divisors.mpr ⟨hr_dvd_M, hM_ne⟩
  have hcard_le :
      (n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n).card ≤
        M.divisors.card := Finset.card_le_card hsub
  have hM_card : M.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) := by
    rw [divisors_card_eq_prod hM_ne]
    have hM_pf_sub : M.primeFactors ⊆ n.primeFactors := by
      intro p hp
      have hp_pos : 0 < M.factorization p := by
        have hp' : p ∈ M.factorization.support := by rwa [Nat.support_factorization]
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
      rw [factorization_prod_primeFactors_div_two] at hp_pos
      have hn_pos : n.factorization p ≠ 0 := by omega
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hn_pos
    have hcongr :
        ∏ p ∈ M.primeFactors, (M.factorization p + 1) =
          ∏ p ∈ M.primeFactors, (n.factorization p / 2 + 1) :=
      Finset.prod_congr rfl fun p _ => by rw [factorization_prod_primeFactors_div_two]
    rw [hcongr]
    refine Finset.prod_subset hM_pf_sub fun p _ hpM => ?_
    have hM0 : M.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hpM
    rw [factorization_prod_primeFactors_div_two] at hM0
    simp [hM0]
  omega

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Odd-target square-fiber core: for odd `n` with all prime factors below `√(n / log n)` and
square-part divisor count `∏ (v_p(n)/2 + 1) > (log n) ^ 2`, the number of square solutions
`r ^ 2 * σ 1 (r ^ 2) = n` (`r ^ 2 ≤ √n`) is at most `(log n) ^ m`. -/
def H1 : Prop :=
  ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    Odd n →
    (∀ p ∈ n.primeFactors, (p : ℝ) ^ 2 * Real.log n < n) →
    (Real.log n) ^ 2 < ((∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) : ℕ) : ℝ) →
    ((n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n).card : ℝ) ≤
      (Real.log n) ^ m

/-- Even-target high-`Ω`, 2-adic-constrained fiber core: for even `n` with all prime factors
below `√(n / log n)` and `2 ^ Ω(n) > (log n) ^ 2`, the number of 2-adic-admissible solutions
`k * σ 1 k = n` (`k ≤ √n`) is at most `(log n) ^ m`. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
    Even n →
    (∀ p ∈ n.primeFactors, (p : ℝ) ^ 2 * Real.log n < n) →
    (Real.log n) ^ 2 < ((2 ^ (∑ p ∈ n.primeFactors, n.factorization p) : ℕ) : ℝ) →
    ((n.divisors.filter fun k =>
        k ≤ n.sqrt ∧ k * σ 1 k = n ∧
        k.factorization 2 +
          (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card ≤
          n.factorization 2).card : ℝ) ≤
      (Real.log n) ^ m

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3.H2 := by
  intro h1 h2
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨max 2 (max m1 m2), ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hm1, hm2, hlog, eventually_ge_atTop 1] with n hn1 hn2 hlog1 hn_pos hprime
  rcases Nat.even_or_odd n with heven | hodd
  · have hfilter_eq :
        (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n) =
        (n.divisors.filter fun k =>
          k ≤ n.sqrt ∧ k * σ 1 k = n ∧
          k.factorization 2 +
            (k.primeFactors.filter fun p => p ≠ 2 ∧ Odd (k.factorization p)).card ≤
            n.factorization 2) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hkd, hkle, heq⟩
        exact ⟨hkd, hkle, heq, two_adic_parity_bound hn_pos heq⟩
      · rintro ⟨hkd, hkle, heq, _⟩
        exact ⟨hkd, hkle, heq⟩
    by_cases hOmega :
        ((2 ^ (∑ p ∈ n.primeFactors, n.factorization p) : ℕ) : ℝ) ≤ (Real.log n) ^ 2
    · have hcard :
          (n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card ≤
            2 ^ (∑ p ∈ n.primeFactors, n.factorization p) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans
          (divisors_card_le_two_pow_bigOmega (by omega))
      have hcardR :
          ((n.divisors.filter fun k => k ≤ n.sqrt ∧ k * σ 1 k = n).card : ℝ) ≤
            ((2 ^ (∑ p ∈ n.primeFactors, n.factorization p) : ℕ) : ℝ) := by exact_mod_cast hcard
      exact (hcardR.trans hOmega).trans (pow_le_pow_right₀ hlog1 (le_max_left _ _))
    · rw [hfilter_eq]
      exact (hn2 heven hprime (lt_of_not_ge hOmega)).trans
        (pow_le_pow_right₀ hlog1 ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [odd_fiber_card_eq_sq_card hn_pos hodd]
    by_cases hhalf :
        ((∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) : ℕ) : ℝ) ≤ (Real.log n) ^ 2
    · have hcard := odd_sq_fiber_card_le_half_divisors hn_pos
      have hcardR :
          ((n.divisors.filter fun r => r ^ 2 ≤ n.sqrt ∧ r ^ 2 * σ 1 (r ^ 2) = n).card : ℝ) ≤
            ((∏ p ∈ n.primeFactors, (n.factorization p / 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcard
      exact (hcardR.trans hhalf).trans (pow_le_pow_right₀ hlog1 (le_max_left _ _))
    · exact (hn1 hodd hprime (lt_of_not_ge hhalf)).trans
        (pow_le_pow_right₀ hlog1 ((le_max_left _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R3_H2_R1
