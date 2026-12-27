import OMAReductions.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1
import Mathlib

namespace OMA_H2_Proof

open ArithmeticFunction Finset
open scoped sigma

/-- The target lower bound for odd perfect numbers coprime to 3. -/
private abbrev B : ℕ := 1624996365259988015417170889385825904

/-! ### Part 1: Basic `σ 1` lemmas -/

private lemma sigma_pp_eq {q e : ℕ} (hq : q.Prime) :
    σ 1 (q ^ e) = ∑ i ∈ range (e + 1), q ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]

private lemma factorization_pos_of_mem {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) :
    1 ≤ n.factorization q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  exact (hqp.pow_dvd_iff_le_factorization hn).mp (by simpa using Nat.dvd_of_mem_primeFactors hq)

private lemma prime_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
  simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn

private lemma sigma_prod_eq {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
  have h1 : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := (prime_factorization_eq hn).symm
  conv_lhs => rw [h1]
  have hmul : ∀ (s : Finset ℕ), (∀ q ∈ s, q.Prime) →
      σ 1 (∏ q ∈ s, q ^ n.factorization q) = ∏ q ∈ s, σ 1 (q ^ n.factorization q) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simp [isMultiplicative_sigma.map_one]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hap : a.Prime := hs a (Finset.mem_cons_self a s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
      have hcop : (a ^ n.factorization a).Coprime (∏ q ∈ s, q ^ n.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes hap (hsp q hq)).mpr (fun h => ha (h ▸ hq))).pow _ _
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hsp]
  exact hmul n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)

private lemma coprime_pow_sigma_pp {q e : ℕ} (hq : q.Prime) :
    (q ^ e).Coprime (σ 1 (q ^ e)) := by
  refine Nat.Coprime.pow_left e ?_
  rw [hq.coprime_iff_not_dvd, sigma_pp_eq hq]
  intro hd
  have hsum : ∑ i ∈ range (e + 1), q ^ i = 1 + q * ∑ i ∈ range e, q ^ i := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', Finset.mul_sum]
    ring
  rw [hsum] at hd
  exact hq.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right q _)).mp hd)

private lemma sigma_pp_dvd_sigma {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) :
    σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
  rw [sigma_prod_eq hn]
  exact Finset.dvd_prod_of_mem _ hq

private lemma geom_sum_two_pow (k : ℕ) :
    ∑ i ∈ range (k + 1), (2 : ℕ) ^ i = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    rw [show 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) by ring]
    omega

/-! ### Part 2: Even perfect numbers -/

private lemma sigma_eq_add_dvd_eq_one {m k t : ℕ} (hm : m = k * t) (hk : 2 ≤ k) (ht : 0 < t)
    (hs : σ 1 m = m + t) : t = 1 := by
  by_contra h1
  have ht2 : 2 ≤ t := by omega
  have htm : t < m := by nlinarith
  have hd1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hdt : t ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨k, by linarith⟩, by omega⟩
  have hdm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsub : ({1, t, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsum : ∑ d ∈ ({1, t, m} : Finset ℕ), d ≤ σ 1 m := by
    rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    exact Finset.sum_le_sum_of_subset hsub
  have heq : ∑ d ∈ ({1, t, m} : Finset ℕ), d = 1 + t + m := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  omega

private lemma even_case {n : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n) (heven : 2 ∣ n) :
    n = 6 ∨ n = 28 ∨ 8 ∣ n := by
  set k := n.factorization 2 with hk_def
  set m := n / 2 ^ k with hm_def
  have hpow_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : 2 ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have hpow1 : 2 ^ (k + 1) ∣ n := by
      rw [← hn_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ k) h2m
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow1
    omega
  have hk_pos : 1 ≤ k := by
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
      (by simpa using heven : 2 ^ 1 ∣ n)
    omega
  by_cases hk3 : 3 ≤ k
  · right; right
    exact (Nat.pow_dvd_pow 2 hk3).trans hpow_dvd
  have hcop : (2 ^ k).Coprime m :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_odd).pow_left k
  have hsig_mul : σ 1 (2 ^ k) * σ 1 m = 2 * (2 ^ k * m) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hn_eq, hperf]
  have hsig_pow : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [sigma_pp_eq Nat.prime_two, geom_sum_two_pow]
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hn_eq; omega
    · exact hpos
  interval_cases k
  · left
    rw [hsig_pow] at hsig_mul
    norm_num at hsig_mul
    have h3m : 3 ∣ m := by
      have : 3 ∣ 4 * m := by rw [show 4 * m = 3 * σ 1 m by omega]; exact dvd_mul_right 3 _
      exact (by norm_num : (3 : ℕ).Coprime 4).dvd_of_dvd_mul_left this
    obtain ⟨t, ht⟩ := h3m
    have hst : σ 1 m = m + t := by omega
    have ht1 : t = 1 := sigma_eq_add_dvd_eq_one ht (by norm_num) (by omega) hst
    subst ht1; omega
  · right; left
    rw [hsig_pow] at hsig_mul
    norm_num at hsig_mul
    have h7m : 7 ∣ m := by
      have : 7 ∣ 8 * m := by rw [show 8 * m = 7 * σ 1 m by omega]; exact dvd_mul_right 7 _
      exact (by norm_num : (7 : ℕ).Coprime 8).dvd_of_dvd_mul_left this
    obtain ⟨t, ht⟩ := h7m
    have hst : σ 1 m = m + t := by omega
    have ht1 : t = 1 := sigma_eq_add_dvd_eq_one ht (by norm_num) (by omega) hst
    subst ht1; omega

/-! ### Part 3: Core lemmas for odd perfect numbers coprime to 3 -/

private lemma sigma_pp_mod2_of_even {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : Even e) :
    σ 1 (q ^ e) % 2 = 1 := by
  rw [sigma_pp_eq hq]
  have hqmod : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hsum : (∑ i ∈ range (e + 1), q ^ i) % 2 = (e + 1) % 2 := by
    rw [Finset.sum_nat_mod]
    have : ∀ i ∈ range (e + 1), q ^ i % 2 = 1 := fun i _ => by
      rw [Nat.pow_mod, hqmod, one_pow]
      rfl
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hsum]
  rcases he with ⟨k, rfl⟩
  omega

private lemma sum_pow3_mod4 (m : ℕ) : (∑ i ∈ range (2 * m + 2), (3 : ℕ) ^ i) % 4 = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (3 : ℕ) ^ (2 * m + 2) % 4 = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num [Nat.pow_mod]
    have h2 : (3 : ℕ) ^ (2 * m + 3) % 4 = 3 := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1]
    omega

private lemma sum_pow2_mod3 (m : ℕ) : (∑ i ∈ range (2 * m + 2), (2 : ℕ) ^ i) % 3 = 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (2 : ℕ) ^ (2 * m + 2) % 3 = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num [Nat.pow_mod]
    have h2 : (2 : ℕ) ^ (2 * m + 3) % 3 = 2 := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ, Nat.mul_mod, h1]
    omega

private lemma sigma_pp_mod4_of_odd {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : Odd e) :
    (q % 4 = 1 ∧ e % 4 = 1 ∧ σ 1 (q ^ e) % 4 = 2) ∨ 4 ∣ σ 1 (q ^ e) := by
  rw [sigma_pp_eq hq]
  have hqmod : q % 4 = 1 ∨ q % 4 = 3 := by have := hq.eq_two_or_odd; omega
  rcases he with ⟨k, rfl⟩
  have hsum : (∑ i ∈ range (2 * k + 2), q ^ i) % 4 =
      (∑ i ∈ range (2 * k + 2), (q % 4) ^ i) % 4 := by
    calc (∑ i ∈ range (2 * k + 2), q ^ i) % 4
        = (∑ i ∈ range (2 * k + 2), q ^ i % 4) % 4 := Finset.sum_nat_mod _ _ _
      _ = (∑ i ∈ range (2 * k + 2), (q % 4) ^ i % 4) % 4 := by
          congr 1; exact Finset.sum_congr rfl fun i _ => Nat.pow_mod q i 4
      _ = (∑ i ∈ range (2 * k + 2), (q % 4) ^ i) % 4 := (Finset.sum_nat_mod _ _ _).symm
  rcases hqmod with hq1 | hq3
  · rw [hq1] at hsum
    have hs : (∑ i ∈ range (2 * k + 2), (1 : ℕ) ^ i) = 2 * k + 2 := by simp
    rw [hs] at hsum
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    by_cases hk : k % 2 = 0
    · left; refine ⟨hq1, by omega, by omega⟩
    · right; omega
  · right
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    rw [hq3, sum_pow3_mod4] at hsum
    omega

private lemma three_dvd_sigma_pp_of_mod3_eq2_odd {q e : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    (he : Odd e) : 3 ∣ σ 1 (q ^ e) := by
  rw [sigma_pp_eq hq]
  rcases he with ⟨k, rfl⟩
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  have hsum : (∑ i ∈ range (2 * k + 2), q ^ i) % 3 =
      (∑ i ∈ range (2 * k + 2), (2 : ℕ) ^ i) % 3 := by
    calc (∑ i ∈ range (2 * k + 2), q ^ i) % 3
        = (∑ i ∈ range (2 * k + 2), q ^ i % 3) % 3 := Finset.sum_nat_mod _ _ _
      _ = (∑ i ∈ range (2 * k + 2), (2 : ℕ) ^ i % 3) % 3 := by
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Nat.pow_mod, hq3]
      _ = (∑ i ∈ range (2 * k + 2), (2 : ℕ) ^ i) % 3 := (Finset.sum_nat_mod _ _ _).symm
  rw [sum_pow2_mod3] at hsum
  omega

private lemma sigma_pp_mod3_of_mod3_eq1 {q e : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1) :
    σ 1 (q ^ e) % 3 = (e + 1) % 3 := by
  rw [sigma_pp_eq hq, Finset.sum_nat_mod]
  have : ∀ i ∈ range (e + 1), q ^ i % 3 = 1 := fun i _ => by
    rw [Nat.pow_mod, hq3, one_pow]; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma euler_opn_coprime3 {n : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    ∃ p ∈ n.primeFactors,
      Odd (n.factorization p) ∧ p % 12 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p →
        Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
        (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2) := by
  have hn0 : n ≠ 0 := by omega
  have h2n_mod4 : (2 * n) % 4 = 2 := by rcases hodd with ⟨k, rfl⟩; omega
  have hnot4 : ¬ 4 ∣ σ 1 n := by rw [hperf]; omega
  have hprod := sigma_prod_eq hn0
  have hex : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra hall
    push Not at hall
    have hprod_odd : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)) % 2 = 1 := by
      rw [Finset.prod_nat_mod]
      have : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) % 2 = 1 := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hq2 : q ≠ 2 := by
          intro h2; subst h2
          exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
        exact sigma_pp_mod2_of_even hqp hq2 (Nat.not_odd_iff_even.mp (hall q hq))
      rw [Finset.prod_congr rfl this, Finset.prod_const_one]
      rfl
    rw [← hprod, hperf] at hprod_odd
    omega
  obtain ⟨p, hp, hpo⟩ := hex
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hpdvd : σ 1 (p ^ n.factorization p) ∣ σ 1 n := sigma_pp_dvd_sigma hn0 hp
  have hp4 : p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧ σ 1 (p ^ n.factorization p) % 4 = 2 := by
    rcases sigma_pp_mod4_of_odd hpp hp2 hpo with h | h4
    · exact h
    · exact (hnot4 (h4.trans hpdvd)).elim
  have hp3 : ¬ 3 ∣ σ 1 (p ^ n.factorization p) := by
    intro h3d
    have : 3 ∣ 2 * n := hperf ▸ h3d.trans hpdvd
    exact h3 ((by norm_num : (3 : ℕ).Coprime 2).dvd_of_dvd_mul_left this)
  have hp_mod3 : p % 3 ≠ 2 := fun hm => hp3 (three_dvd_sigma_pp_of_mod3_eq2_odd hpp hm hpo)
  have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hp_mod3_1 : p % 3 = 1 := by
    have : p % 3 ≠ 0 := fun h0 => h3 ((Nat.dvd_of_mod_eq_zero h0).trans (Nat.dvd_of_mem_primeFactors hp))
    omega
  have hp12 : p % 12 = 1 := by omega
  refine ⟨p, hp, hpo, hp12, hp4.2.1, ?_⟩
  intro q hq hqp
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have hq_even : Even (n.factorization q) := by
    by_contra hno
    have hqo : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hno
    have h2p : 2 ∣ σ 1 (p ^ n.factorization p) := by omega
    have h2q : 2 ∣ σ 1 (q ^ n.factorization q) := by
      rcases sigma_pp_mod4_of_odd hqprime hq2 hqo with h | h4 <;> omega
    have h4dvd : 4 ∣ σ 1 n := by
      rw [hprod]
      have hpair : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hdp : σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) ∣
          ∏ r ∈ n.primeFactors, σ 1 (r ^ n.factorization r) := by
        have := Finset.prod_dvd_prod_of_subset _ _ (fun r => σ 1 (r ^ n.factorization r)) hpair
        rwa [Finset.prod_pair hqp.symm] at this
      exact (Nat.mul_dvd_mul h2p h2q).trans hdp
    exact hnot4 h4dvd
  have hq_pos : 1 ≤ n.factorization q := factorization_pos_of_mem hn0 hq
  have hq_ge2 : 2 ≤ n.factorization q := by rcases hq_even with ⟨k, hk⟩; omega
  refine ⟨hq_even, hq_ge2, ?_⟩
  intro hq3
  have hq_not3 : ¬ 3 ∣ σ 1 (q ^ n.factorization q) := by
    intro h3d
    have : 3 ∣ 2 * n := hperf ▸ h3d.trans (sigma_pp_dvd_sigma hn0 hq)
    exact h3 ((by norm_num : (3 : ℕ).Coprime 2).dvd_of_dvd_mul_left this)
  have hm3 := sigma_pp_mod3_of_mod3_eq1 hqprime (e := n.factorization q) hq3
  have hne2 : n.factorization q % 3 ≠ 2 := by omega
  rcases hq_even with ⟨k, hk⟩
  constructor <;> omega

private lemma mem_primeFactors_of_dvd_sigma_pp {n q r : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hq : q ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ σ 1 (q ^ n.factorization q)) : r ∈ n.primeFactors := by
  have hd2n : r ∣ 2 * n := hperf ▸ hd.trans (sigma_pp_dvd_sigma (by omega) hq)
  have hcop : r.Coprime 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  exact Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left hd2n, by omega⟩

private lemma sigma_pp_dvd_n_of_even_exp {n q : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (hq : q ∈ n.primeFactors) (he : Even (n.factorization q)) :
    σ 1 (q ^ n.factorization q) ∣ n := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have hd2n : σ 1 (q ^ n.factorization q) ∣ 2 * n := hperf ▸ sigma_pp_dvd_sigma (by omega) hq
  have hm := sigma_pp_mod2_of_even hqp hq2 he
  have hcop : (σ 1 (q ^ n.factorization q)).Coprime 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  exact hcop.dvd_of_dvd_mul_left hd2n

private lemma mul_sigma_pp_le_n {n q : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (hq : q ∈ n.primeFactors) (he : Even (n.factorization q)) :
    q ^ n.factorization q * σ 1 (q ^ n.factorization q) ≤ n := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have h1 : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have h2 : σ 1 (q ^ n.factorization q) ∣ n := sigma_pp_dvd_n_of_even_exp hn hperf hodd hq he
  exact Nat.le_of_dvd (by omega) ((coprime_pow_sigma_pp hqp).mul_dvd_of_dvd_of_dvd h1 h2)

private lemma gt_B_of_pow_ge {n q : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (hq : q ∈ n.primeFactors) (he : Even (n.factorization q))
    (hge : 1274753452762286300 ≤ q ^ n.factorization q) : B < n := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hle := mul_sigma_pp_le_n hn hperf hodd hq he
  have hsig_ge : q ^ n.factorization q ≤ σ 1 (q ^ n.factorization q) := by
    rw [sigma_pp_eq hqp, Finset.sum_range_succ]; omega
  have hsq : 1274753452762286300 * 1274753452762286300 ≤
      q ^ n.factorization q * σ 1 (q ^ n.factorization q) :=
    Nat.mul_le_mul hge (hge.trans hsig_ge)
  exact lt_of_lt_of_le (by norm_num [B]) (hsq.trans hle)

/-- `geom_sum_mul` in `ℕ`: `(∑ i < k, q^i) * (q - 1) = q^k - 1` for `q ≥ 1`. -/
private lemma geom_sum_mul_nat (q k : ℕ) (hq : 1 ≤ q) :
    (∑ i ∈ range k, q ^ i) * (q - 1) = q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ q ^ k := Nat.one_le_pow k q hq
    have h2 : q ^ k * (q - 1) = q ^ (k + 1) - q ^ k := by
      rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
    rw [h2]
    have h3 : q ^ k ≤ q ^ (k + 1) := by rw [pow_succ]; nlinarith
    omega

private lemma abundancy_nat {n : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n) :
    2 * ∏ q ∈ n.primeFactors, (q - 1) < ∏ q ∈ n.primeFactors, q := by
  have hn0 : n ≠ 0 := by omega
  have hstep : ∀ q ∈ n.primeFactors,
      σ 1 (q ^ n.factorization q) * (q - 1) < q ^ n.factorization q * q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [sigma_pp_eq hqp, geom_sum_mul_nat q (n.factorization q + 1) hqp.one_le, pow_succ]
    have : 0 < q ^ n.factorization q * q := Nat.mul_pos (Nat.pow_pos hqp.pos) hqp.pos
    omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hprod_lt :
      ∏ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q) * (q - 1)) <
      ∏ q ∈ n.primeFactors, (q ^ n.factorization q * q) := by
    refine Finset.prod_lt_prod_of_nonempty ?_ hstep hne
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hsig_pos : 0 < σ 1 (q ^ n.factorization q) := by
      rw [sigma_pp_eq hqp, Finset.sum_range_succ]
      exact Nat.add_pos_right _ (Nat.pow_pos hqp.pos)
    exact Nat.mul_pos hsig_pos (by have := hqp.two_le; omega)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← sigma_prod_eq hn0,
      prime_factorization_eq hn0, hperf] at hprod_lt
  nlinarith

private lemma abundancy_real {n : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n) :
    (2 : ℝ) < ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hnat := abundancy_nat hn hperf
  have hpos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) := by
    refine Finset.prod_pos fun q hq => ?_
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    linarith
  have hreal : (2 : ℝ) * ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) <
      ∏ q ∈ n.primeFactors, (q : ℝ) := by
    have hcast : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) <
        ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) := by exact_mod_cast hnat
    have hsub : ((∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) =
        ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) := by
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun q hq => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le, Nat.cast_one]
    rw [Nat.cast_mul, Nat.cast_ofNat, hsub, Nat.cast_prod] at hcast
    exact hcast
  rw [Finset.prod_div_distrib]
  exact (lt_div_iff₀ hpos).mpr hreal

private lemma prod_pow_le_n {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ n.primeFactors)
    {f : ℕ → ℕ} (hf : ∀ q ∈ S, f q ≤ n.factorization q) :
    ∏ q ∈ S, q ^ f q ≤ n := by
  have hd : ∏ q ∈ S, q ^ f q ∣ ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
    calc ∏ q ∈ S, q ^ f q
        ∣ ∏ q ∈ S, q ^ n.factorization q :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => Nat.pow_dvd_pow q (hf q hq))
      _ ∣ ∏ q ∈ n.primeFactors, q ^ n.factorization q := Finset.prod_dvd_prod_of_subset _ _ _ hS
  rw [prime_factorization_eq (by omega)] at hd
  exact Nat.le_of_dvd hn hd

private lemma dvd_sigma_not_3 {n q : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (h3 : ¬ 3 ∣ n) (hq : q ∈ n.primeFactors) : ¬ 3 ∣ σ 1 (q ^ n.factorization q) := by
  intro hd
  have : 3 ∣ 2 * n := hperf ▸ hd.trans (sigma_pp_dvd_sigma (by omega) hq)
  exact h3 ((by norm_num : (3 : ℕ).Coprime 2).dvd_of_dvd_mul_left this)

private lemma not_dvd_of_not_mem {n q e : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q = e)
    (h : ∃ r, r.Prime ∧ r ≠ 2 ∧ r ∣ σ 1 (q ^ e) ∧ r ∉ n.primeFactors) : False := by
  obtain ⟨r, hr, hr2, hd, hnm⟩ := h
  exact hnm (mem_primeFactors_of_dvd_sigma_pp hn hperf hq hr hr2 (he ▸ hd))

/-! ### Part 4: Analytic power bound `(r / (r - 1)) ^ 191 ≤ r ^ 2` for `r ≥ 29` -/

private lemma ratio_pow_191_le_sq {r : ℕ} (hr : 29 ≤ r) :
    ((r : ℝ) / ((r : ℝ) - 1)) ^ 191 ≤ (r : ℝ) ^ 2 := by
  by_cases h29 : r = 29
  · subst h29; norm_num
  have hr30 : (30 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 30 ≤ r by omega)
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog : Real.log ((r : ℝ) / ((r : ℝ) - 1)) ≤ 1 / ((r : ℝ) - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hr_pos hrm1_pos)
    have heq : (r : ℝ) / ((r : ℝ) - 1) - 1 = 1 / ((r : ℝ) - 1) := by field_simp; ring
    linarith
  have hexp_bound : Real.exp (191 / ((r : ℝ) - 1)) ≤ (r : ℝ) ^ 2 := by
    have h1 : 191 / ((r : ℝ) - 1) ≤ (132 : ℝ) / 20 := by
      rw [div_le_div_iff₀ hrm1_pos (by norm_num)]
      linarith
    have h2 : Real.exp ((132 : ℝ) / 20) ≤ (900 : ℝ) := by
      have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hpow : Real.exp 33 ≤ (2.7182818286 : ℝ) ^ 33 := by
        rw [show (33 : ℝ) = (33 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 33
      have hnum : (2.7182818286 : ℝ) ^ 33 ≤ (900 : ℝ) ^ 5 := by norm_num
      have h5 : (Real.exp ((132 : ℝ) / 20)) ^ 5 = Real.exp 33 := by
        rw [← Real.exp_nat_mul]; norm_num
      by_contra hlt
      push Not at hlt
      have : (900 : ℝ) ^ 5 < (Real.exp ((132 : ℝ) / 20)) ^ 5 := by
        exact pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      linarith
    have h3 : (900 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    exact (Real.exp_le_exp.mpr h1).trans (h2.trans h3)
  calc ((r : ℝ) / ((r : ℝ) - 1)) ^ 191
      = Real.exp ((191 : ℕ) * Real.log ((r : ℝ) / ((r : ℝ) - 1))) := by
        rw [Real.exp_nat_mul, Real.exp_log (div_pos hr_pos hrm1_pos)]
    _ ≤ Real.exp (191 / ((r : ℝ) - 1)) := by
        refine Real.exp_le_exp.mpr ?_
        have h := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 191)
        have heq : (191 : ℝ) * (1 / ((r : ℝ) - 1)) = 191 / ((r : ℝ) - 1) := by ring
        rw [Nat.cast_ofNat]
        linarith
    _ ≤ (r : ℝ) ^ 2 := hexp_bound

private lemma ratio_pow_191_le_non_special {n p r : ℕ}
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    (hr : r ∈ n.primeFactors) (hrp : r ≠ p) (hr5 : 5 ≤ r)
    (hr_ne : r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23)) :
    ((r : ℝ) / ((r : ℝ) - 1)) ^ 191 ≤ (r : ℝ) ^ n.factorization r := by
  have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr
  have ⟨_, hge2, hmod3⟩ := hp_spec r hr hrp
  by_cases h19 : r = 19
  · subst h19
    have h4 : 4 ≤ n.factorization 19 := (hmod3 (by norm_num)).1
    calc ((19 : ℝ) / (19 - 1)) ^ 191 ≤ (19 : ℝ) ^ 4 := by norm_num
      _ ≤ (19 : ℝ) ^ n.factorization 19 := pow_le_pow_right₀ (by norm_num) h4
  by_cases h23 : r = 23
  · subst h23
    have h4 : 4 ≤ n.factorization 23 := hr_ne.2.2.2.2.2 rfl
    calc ((23 : ℝ) / (23 - 1)) ^ 191 ≤ (23 : ℝ) ^ 4 := by norm_num
      _ ≤ (23 : ℝ) ^ n.factorization 23 := pow_le_pow_right₀ (by norm_num) h4
  have h29 : 29 ≤ r := by
    by_contra hlt
    push Not at hlt
    interval_cases r
    · exact hr_ne.1 rfl
    · exact (by norm_num : ¬ Nat.Prime 6) hrp'
    · exact hr_ne.2.1 rfl
    · exact (by norm_num : ¬ Nat.Prime 8) hrp'
    · exact (by norm_num : ¬ Nat.Prime 9) hrp'
    · exact (by norm_num : ¬ Nat.Prime 10) hrp'
    · exact hr_ne.2.2.1 rfl
    · exact (by norm_num : ¬ Nat.Prime 12) hrp'
    · exact hr_ne.2.2.2.1 rfl
    · exact (by norm_num : ¬ Nat.Prime 14) hrp'
    · exact (by norm_num : ¬ Nat.Prime 15) hrp'
    · exact (by norm_num : ¬ Nat.Prime 16) hrp'
    · exact hr_ne.2.2.2.2.1 rfl
    · exact (by norm_num : ¬ Nat.Prime 18) hrp'
    · exact h19 rfl
    · exact (by norm_num : ¬ Nat.Prime 20) hrp'
    · exact (by norm_num : ¬ Nat.Prime 21) hrp'
    · exact (by norm_num : ¬ Nat.Prime 22) hrp'
    · exact h23 rfl
    · exact (by norm_num : ¬ Nat.Prime 24) hrp'
    · exact (by norm_num : ¬ Nat.Prime 25) hrp'
    · exact (by norm_num : ¬ Nat.Prime 26) hrp'
    · exact (by norm_num : ¬ Nat.Prime 27) hrp'
    · exact (by norm_num : ¬ Nat.Prime 28) hrp'
  calc ((r : ℝ) / ((r : ℝ) - 1)) ^ 191 ≤ (r : ℝ) ^ 2 := ratio_pow_191_le_sq h29
    _ ≤ (r : ℝ) ^ n.factorization r := pow_le_pow_right₀ (by exact_mod_cast hrp'.one_le) hge2

private lemma bound_from_set {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {U : Finset ℕ} (hU : U ⊆ n.primeFactors)
    (hsmall : ∀ r ∈ n.primeFactors, r ∉ U →
      r ≠ p ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23)) :
    (∏ q ∈ U, (q : ℝ) ^ n.factorization q) *
      ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191 ≤ (n : ℝ) := by
  set T := n.primeFactors \ U
  have hdisj : Disjoint U T := disjoint_sdiff_self_right
  have hunion : U ∪ T = n.primeFactors := Finset.union_sdiff_of_subset hU
  have hprod_pos_U : (0 : ℝ) < ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) := by
    refine Finset.prod_pos fun q hq => ?_
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hU hq)).two_le
    exact div_pos (by linarith) (by linarith)
  have hab := abundancy_real hn hperf
  rw [← hunion, Finset.prod_union hdisj] at hab
  have hu_le : (2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      ∏ r ∈ T, ((r : ℝ) / ((r : ℝ) - 1)) :=
    le_of_lt ((div_lt_iff₀ hprod_pos_U).mpr (by linarith))
  have hnn : (0 : ℝ) ≤ (2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) :=
    div_nonneg (by norm_num) hprod_pos_U.le
  have hT_pow : ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191 ≤
      ∏ r ∈ T, (r : ℝ) ^ n.factorization r := by
    calc ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191
        ≤ (∏ r ∈ T, ((r : ℝ) / ((r : ℝ) - 1))) ^ 191 := pow_le_pow_left₀ hnn hu_le 191
      _ = ∏ r ∈ T, ((r : ℝ) / ((r : ℝ) - 1)) ^ 191 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ r ∈ T, (r : ℝ) ^ n.factorization r := by
          refine Finset.prod_le_prod ?_ ?_
          · intro r hr
            have hrm : r ∈ n.primeFactors := (Finset.mem_sdiff.mp hr).1
            have : (2 : ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hrm).two_le
            exact pow_nonneg (div_pos (by linarith) (by linarith)).le 191
          · intro r hr
            have ⟨hrm, hrU⟩ := Finset.mem_sdiff.mp hr
            have ⟨hrp, hr5, hr7, hr11, hr13, hr17, hr23⟩ := hsmall r hrm hrU
            have hprime := Nat.prime_of_mem_primeFactors hrm
            have hr2 : r ≠ 2 := fun h =>
              (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hrm))
            have hr3 : r ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hrm)
            have hge5 : 5 ≤ r := by
              have h2 : 2 ≤ r := hprime.two_le
              by_contra hlt; push Not at hlt
              interval_cases r
              · exact hr2 rfl
              · exact hr3 rfl
              · exact (by norm_num : ¬ Nat.Prime 4) hprime
            exact ratio_pow_191_le_non_special hp_spec hrm hrp hge5
              ⟨hr5, hr7, hr11, hr13, hr17, hr23⟩
  have hprod_n : (∏ q ∈ U, (q : ℝ) ^ n.factorization q) * (∏ r ∈ T, (r : ℝ) ^ n.factorization r) = (n : ℝ) := by
    rw [← Finset.prod_union hdisj, hunion]
    have hnat := prime_factorization_eq (n := n) (by omega)
    exact_mod_cast hnat
  calc (∏ q ∈ U, (q : ℝ) ^ n.factorization q) *
        ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191
      ≤ (∏ q ∈ U, (q : ℝ) ^ n.factorization q) * (∏ r ∈ T, (r : ℝ) ^ n.factorization r) :=
        mul_le_mul_of_nonneg_left hT_pow (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _)
    _ = (n : ℝ) := hprod_n

private lemma bound_from_set_sp_out {n p p_min : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hpS : p ∉ S) (hp_ge : p_min ≤ p) (hp_min : 2 ≤ p_min)
    (hsmall : ∀ r ∈ n.primeFactors, r ∉ S → r ≠ p →
      r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23)) :
    ((∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ)) *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)))) ^ 191 ≤ (n : ℝ) := by
  set U := insert p S
  have hU : U ⊆ n.primeFactors := Finset.insert_subset hp hS
  have hsm : ∀ r ∈ n.primeFactors, r ∉ U →
      r ≠ p ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23) := by
    intro r hrm hrU
    have hrp : r ≠ p := fun h => hrU (h ▸ Finset.mem_insert_self p S)
    exact ⟨hrp, hsmall r hrm (fun h => hrU (Finset.mem_insert_of_mem h)) hrp⟩
  have hmain := bound_from_set hn hperf hodd h3 hp_spec hU hsm
  have hprod_val : (p_min : ℝ) * ∏ q ∈ S, (q : ℝ) ^ n.factorization q ≤
      ∏ q ∈ U, (q : ℝ) ^ n.factorization q := by
    rw [Finset.prod_insert hpS]
    have hpe : 1 ≤ n.factorization p := factorization_pos_of_mem (by omega) hp
    have hpp : (p_min : ℝ) ≤ (p : ℝ) ^ n.factorization p := by
      calc (p_min : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        _ = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℝ) ^ n.factorization p := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hpe
    exact mul_le_mul_of_nonneg_right hpp (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _)
  have hp_ratio : ((p : ℝ) / ((p : ℝ) - 1)) ≤ ((p_min : ℝ) / ((p_min : ℝ) - 1)) := by
    have h1 : (p_min : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h2 : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hrat_pos : (0 : ℝ) < ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) := by
    refine Finset.prod_pos fun q hq => ?_
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).two_le
    exact div_pos (by linarith) (by linarith)
  have hbase_le : (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) ≤
      (2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.prod_insert hpS]
    have h1 : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    have h1p : (p_min : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have hlhs : (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) =
        (2 : ℝ) / (((p_min : ℝ) / ((p_min : ℝ) - 1)) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) := by
      field_simp
    rw [hlhs]
    exact div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (div_pos (by linarith) (by linarith)) hrat_pos)
      (mul_le_mul_of_nonneg_right hp_ratio hrat_pos.le)
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) := by
    have : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    exact div_nonneg (by linarith) (mul_pos (by linarith) hrat_pos).le
  have hpow_le : ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)))) ^ 191 ≤
      ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191 :=
    pow_le_pow_left₀ hpow_nn hbase_le 191
  have hstep : ((∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ)) *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)))) ^ 191 ≤
      (∏ q ∈ U, (q : ℝ) ^ n.factorization q) * ((2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1))) ^ 191 :=
    mul_le_mul (by linarith) hpow_le (pow_nonneg hpow_nn 191)
      (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _)
  exact hstep.trans hmain

private lemma ratio_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℝ) / ((b : ℝ) - 1) ≤ (a : ℝ) / ((a : ℝ) - 1) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-! ### Part 5: Case 1 — `¬ 5 ∣ n` -/

private lemma case_not_dvd5 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (hp : p ∈ n.primeFactors)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2)) : B < n := by
  let P14 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
  have hge7 : ∀ q ∈ n.primeFactors, 7 ≤ q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := fun h =>
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hq))
    have hq3 : q ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq5 : q ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have h2 : 2 ≤ q := hqp.two_le
    by_contra hlt; push Not at hlt
    interval_cases q
    · exact hq2 rfl
    · exact hq3 rfl
    · exact (by norm_num : ¬ Nat.Prime 4) hqp
    · exact hq5 rfl
    · exact (by norm_num : ¬ Nat.Prime 6) hqp
  have hgap : ∀ k (hk : k + 1 < P14.length) x, P14[k] < x → x < P14[k + 1] → ¬ x.Prime := by
    intro k hk x h1 h2
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
        k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by simp [P14] at hk; omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp [P14] at h1 h2; interval_cases x <;> norm_num)
  have hidx : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ q ∈ l, 7 ≤ q ∧ q.Prime) →
      ∀ i (hi : i < l.length) (hiP : i < P14.length), P14[i] ≤ l[i] := by
    intro l hs hpl i
    induction i with
    | zero => intro hi _; exact (hpl l[0] (List.getElem_mem hi)).1
    | succ i ih =>
      intro hi hiP
      have hprev : P14[i] ≤ l[i] := ih (by omega) (by omega)
      have hlt : l[i] < l[i + 1] := List.pairwise_iff_getElem.mp hs i (i + 1) (by omega) hi (by omega)
      have hpr : (l[i + 1]).Prime := (hpl l[i + 1] (List.getElem_mem hi)).2
      by_contra hcon; push Not at hcon
      exact hgap i hiP l[i + 1] (by omega) hcon hpr
  have hstrict : ∀ (s : Finset ℕ), (s.sort (· ≤ ·)).Pairwise (· < ·) := fun s => by
    have hnd := Finset.sort_nodup s (· ≤ ·)
    have hle := Finset.pairwise_sort s (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
      refine lt_of_le_of_ne h1 fun heq => ?_
      have hfin : (⟨i, hi⟩ : Fin (s.sort (· ≤ ·)).length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd heq
      have hij_eq : i = j := congrArg Fin.val hfin
      omega
  have hcard15 : 15 ≤ n.primeFactors.card := by
    by_contra hlt; push Not at hlt
    set l := n.primeFactors.sort (· ≤ ·)
    have hlen : l.length ≤ 14 := by
      have : l.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
      omega
    have hpl : ∀ q ∈ l, 7 ≤ q ∧ q.Prime := fun q hq =>
      ⟨hge7 q ((Finset.mem_sort _).mp hq), Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hq)⟩
    have hle_P14 : (l.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod ≤
        (P14.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod := by
      have haux : ∀ (a b : List ℕ), a.length ≤ b.length →
          (∀ x ∈ a, 2 ≤ x) → (∀ x ∈ b, 2 ≤ x) →
          (∀ i (hi : i < a.length) (hi' : i < b.length), b[i] ≤ a[i]) →
          (a.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod ≤
          (b.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod := by
        intro a b hab ha hb hc
        induction a generalizing b with
        | nil =>
          simp only [List.map_nil, List.prod_nil]
          exact List.one_le_prod fun x hx => by
            rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            have : (2 : ℝ) ≤ q := by exact_mod_cast hb q hq
            exact (one_le_div (by linarith)).mpr (by linarith)
        | cons a0 as ih =>
          cases b with
          | nil => simp at hab
          | cons b0 bs =>
            simp only [List.map_cons, List.prod_cons]
            have h0 : b0 ≤ a0 := hc 0 (by simp) (by simp)
            have hr := ratio_anti (hb b0 (by simp)) h0
            have ht := ih bs (by simp at hab; omega)
              (fun x hx => ha x (by simp [hx]))
              (fun x hx => hb x (by simp [hx]))
              (fun i hi hi' => hc (i + 1) (by simp; omega) (by simp; omega))
            exact mul_le_mul hr ht
              (List.prod_nonneg fun x hx => by
                rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
                have : (2 : ℝ) ≤ q := by exact_mod_cast ha q (by simp [hq])
                exact (div_pos (by linarith) (by linarith)).le)
              (by
                have : (2 : ℝ) ≤ b0 := by exact_mod_cast hb b0 (by simp)
                exact (div_pos (by linarith) (by linarith)).le)
      exact haux l P14 (by simp [P14]; omega)
        (fun x hx => by have := (hpl x hx).1; omega)
        (by intro x hx; simp [P14] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
        (fun i hi hi' => hidx l (hstrict n.primeFactors) hpl i hi hi')
    have hprod_eq : ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) =
        (l.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod := by
      have : l.toFinset = n.primeFactors := Finset.sort_toFinset _ _
      rw [← this, List.prod_toFinset _ (Finset.sort_nodup _ _)]
    have hP14_lt : (P14.map fun q : ℕ => (q : ℝ) / ((q : ℝ) - 1)).prod ≤ 2 := by
      simp [P14]; norm_num
    have hab := abundancy_real hn hperf
    linarith
  set E := n.primeFactors.erase p
  have hE_card : 14 ≤ E.card := by
    have : E.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem hp
    omega
  set l := E.sort (· ≤ ·)
  have hlen : 14 ≤ l.length := by
    have : l.length = E.card := Finset.length_sort (· ≤ ·)
    omega
  have hpl : ∀ q ∈ l, 7 ≤ q ∧ q.Prime := by
    intro q hq
    have hqm := Finset.mem_of_mem_erase ((Finset.mem_sort _).mp hq)
    exact ⟨hge7 q hqm, Nat.prime_of_mem_primeFactors hqm⟩
  have hprod_ge : (P14.map fun q => q ^ 2).prod ≤ ∏ q ∈ E, q ^ 2 := by
    have hprod_E : ∏ q ∈ E, q ^ 2 = (l.map fun q => q ^ 2).prod := by
      have : l.toFinset = E := Finset.sort_toFinset _ _
      rw [← this, List.prod_toFinset _ (Finset.sort_nodup _ _)]
    rw [hprod_E]
    have haux : ∀ (a b : List ℕ), a.length ≤ b.length →
        (∀ x ∈ b, 1 ≤ x) →
        (∀ i (hi : i < a.length) (hi' : i < b.length), a[i] ≤ b[i]) →
        (a.map fun q => q ^ 2).prod ≤ (b.map fun q => q ^ 2).prod := by
      intro a b hab hb hc
      induction a generalizing b with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        exact List.one_le_prod fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          exact Nat.one_le_pow 2 q (hb q hq)
      | cons a0 as ih =>
        cases b with
        | nil => simp at hab
        | cons b0 bs =>
          simp only [List.map_cons, List.prod_cons]
          have h0 : a0 ≤ b0 := hc 0 (by simp) (by simp)
          have ht := ih bs (by simp at hab; omega) (fun x hx => hb x (by simp [hx]))
            (fun i hi hi' => hc (i + 1) (by simp; omega) (by simp; omega))
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h0 2) ht
    exact haux P14 l (by simp [P14]; omega)
      (fun x hx => by have := (hpl x hx).1; omega)
      (fun i hi hi' => hidx l (hstrict E) hpl i hi' hi)
  have hle_n : ∏ q ∈ E, q ^ 2 ≤ n :=
    prod_pow_le_n (n := n) (by omega) (Finset.erase_subset p n.primeFactors)
      (fun q hq => (hp_spec q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)).2.1)
  have hval : B < (P14.map fun q => q ^ 2).prod := by simp [P14]; norm_num
  omega

/-! ### Part 6: Helpers for Cases 2 & 3 -/

/-- Helper to derive `n.factorization q = e` or `e' ≤ n.factorization q` when `Even e` and `e₀ ≤ e`. -/
private lemma prime_mem_of_dvd_pp {n q e r : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q = e)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ σ 1 (q ^ e)) : r ∈ n.primeFactors :=
  mem_primeFactors_of_dvd_sigma_pp hn hperf hq hr hr2 (he ▸ hd)

private lemma sigma_pp_eval_dvd {q e : ℕ} (hq : q.Prime) (d : ℕ)
    (hd : d ∣ ∑ i ∈ range (e + 1), q ^ i) : d ∣ σ 1 (q ^ e) := by
  rwa [sigma_pp_eq hq]

private lemma not_three_dvd_of_even_mod3_eq1 {n q : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (h3 : ¬ 3 ∣ n) (hq : q ∈ n.primeFactors) (hq3 : q % 3 = 1) :
    (n.factorization q + 1) % 3 ≠ 0 := by
  intro h0
  have h := sigma_pp_mod3_of_mod3_eq1 (Nat.prime_of_mem_primeFactors hq) (e := n.factorization q) hq3
  exact dvd_sigma_not_3 hn hperf h3 hq (Nat.dvd_of_mod_eq_zero (by omega))

/-- For any odd `a`, `(1 + q) ∣ σ 1 (q ^ a)`. -/
private lemma one_add_dvd_sigma_pp_of_odd {q a : ℕ} (hq : q.Prime) (ha : Odd a) :
    1 + q ∣ σ 1 (q ^ a) := by
  rw [sigma_pp_eq hq]
  rcases ha with ⟨k, rfl⟩
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : q ^ (2 * k + 1 + 1) + q ^ (2 * k + 1 + 1 + 1) = q ^ (2 * k + 1 + 1) * (1 + q) := by
      ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_left _ _)

/-- If `n` is an odd perfect number with `3 ∤ n`, `q ∈ n.primeFactors`, and `q % 12 ≠ 1`,
then `q ≠ p`, `Even (n.factorization q)`, `2 ≤ n.factorization q`, and `q % 3 = 1 → 4 ≤ n.factorization q`. -/
private lemma ne_special_of_mod12 {n p q : ℕ} (hp12 : p % 12 = 1) (hq12 : q % 12 ≠ 1) :
    q ≠ p := fun h => hq12 (h ▸ hp12)

/-- Convenient wrapper: if `n.factorization q` is odd and `7 ∣ 1 + q`, then `7 ∈ n.primeFactors`. -/
private lemma seven_mem_of_p_eq_13 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hp : p ∈ n.primeFactors) (hpo : Odd (n.factorization p)) (h7 : ¬ 7 ∣ n) : p ≠ 13 := by
  intro h13
  subst h13
  have hd : 7 ∣ σ 1 (13 ^ n.factorization 13) :=
    (by norm_num : (7 : ℕ) ∣ 1 + 13).trans (one_add_dvd_sigma_pp_of_odd (by norm_num) hpo)
  exact h7 (Nat.dvd_of_mem_primeFactors (mem_primeFactors_of_dvd_sigma_pp hn hperf hp (by norm_num) (by norm_num) hd))

/-- Master numeric closure helper for `bound_from_set_sp_out`:
if `base * p_min * (2 * (p_min - 1) / (p_min * rat)) ^ 191 > B` and `base ≤ ∏ q ∈ S, q ^ e_q`
and `rat = ∏ q ∈ S, q / (q - 1)`, then `B < n`. -/
private lemma gt_B_of_bound_191 {n p p_min : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hpS : p ∉ S) (hp_ge : p_min ≤ p) (hp_min : 2 ≤ p_min)
    (hsmall : ∀ r ∈ n.primeFactors, r ∉ S → r ≠ p →
      r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23))
    {base : ℝ} (hbase : base ≤ ∏ q ∈ S, (q : ℝ) ^ n.factorization q)
    {rat : ℝ} (hrat : ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat) (hrat_pos : 0 < rat)
    (hnum : (B : ℝ) < (base * (p_min : ℝ)) *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat)) ^ 191) : B < n := by
  have hmain := bound_from_set_sp_out hn hperf hodd h3 hp hp_spec hS hpS hp_ge hp_min hsmall
  have hp_pos : (0 : ℝ) < (p_min : ℝ) := by exact_mod_cast (by omega : 0 < p_min)
  have hpm1_pos : (0 : ℝ) < (p_min : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    linarith
  have hprod_rat_pos : (0 : ℝ) < ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
    Finset.prod_pos fun q hq => by
      have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).two_le
      exact div_pos (by linarith) (by linarith)
  have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat) :=
    div_nonneg (by linarith) (mul_pos hp_pos hrat_pos).le
  have hdiv : (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat) ≤
      (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos hp_pos hprod_rat_pos)
      (mul_le_mul_of_nonneg_left hrat hp_pos.le)
  have hlt : (B : ℝ) < ((∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ)) *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)))) ^ 191 := by
    refine lt_of_lt_of_le hnum ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_right hbase hp_pos.le)
      (pow_le_pow_left₀ hbase_nn hdiv 191) (pow_nonneg hbase_nn 191)
      (mul_nonneg (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _) hp_pos.le)
  have hreal : (B : ℝ) < (n : ℝ) := lt_of_lt_of_le hlt hmain
  exact_mod_cast hreal

/-- Even simpler version when `extra_mult` is a known odd factor of `n` (coprime to `∏ q ∈ S, q^e_q`
and without assuming `p ∤ extra_mult`): we drop the extra `* p_min` factor! -/
private lemma gt_B_of_bound_191_no_pmul {n p p_min : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (hp : p ∈ n.primeFactors)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hpS : p ∉ S) (hp_ge : p_min ≤ p) (hp_min : 2 ≤ p_min)
    (hsmall : ∀ r ∈ n.primeFactors, r ∉ S → r ≠ p →
      r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 17 ∧ (r = 23 → 4 ≤ n.factorization 23))
    {base : ℝ} (hbase : base ≤ ∏ q ∈ S, (q : ℝ) ^ n.factorization q)
    {rat : ℝ} (hrat : ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat) (hrat_pos : 0 < rat)
    (hnum : (B : ℝ) < base *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat)) ^ 191) : B < n := by
  have hmain := bound_from_set_sp_out hn hperf hodd h3 hp hp_spec hS hpS hp_ge hp_min hsmall
  have hp_pos : (0 : ℝ) < (p_min : ℝ) := by exact_mod_cast (by omega : 0 < p_min)
  have hpm1_pos : (0 : ℝ) < (p_min : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    linarith
  have hp1 : (1 : ℝ) ≤ (p_min : ℝ) := by
    have : (2 : ℝ) ≤ (p_min : ℝ) := by exact_mod_cast hp_min
    linarith
  have hprod_rat_pos : (0 : ℝ) < ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
    Finset.prod_pos fun q hq => by
      have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).two_le
      exact div_pos (by linarith) (by linarith)
  have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat) :=
    div_nonneg (by linarith) (mul_pos hp_pos hrat_pos).le
  have hdiv : (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * rat) ≤
      (2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) :=
    div_le_div_of_nonneg_left (by linarith) (mul_pos hp_pos hprod_rat_pos)
      (mul_le_mul_of_nonneg_left hrat hp_pos.le)
  have hbase_le : base ≤ (∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ) := by
    calc base ≤ ∏ q ∈ S, (q : ℝ) ^ n.factorization q := hbase
      _ ≤ (∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ) :=
        le_mul_of_one_le_right (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _) hp1
  have hlt : (B : ℝ) < ((∏ q ∈ S, (q : ℝ) ^ n.factorization q) * (p_min : ℝ)) *
      ((2 : ℝ) * ((p_min : ℝ) - 1) / ((p_min : ℝ) * ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)))) ^ 191 := by
    refine lt_of_lt_of_le hnum ?_
    refine mul_le_mul hbase_le (pow_le_pow_left₀ hbase_nn hdiv 191) (pow_nonneg hbase_nn 191)
      (mul_nonneg (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _) hp_pos.le)
  have hreal : (B : ℝ) < (n : ℝ) := lt_of_lt_of_le hlt hmain
  exact_mod_cast hreal

/-- Lower bound on `p` given `p % 12 = 1` and `p.Prime`. -/
private lemma p_ge_13 {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1) : 13 ≤ p := by
  have := hp.two_le; omega

/-- Lower bound on `p` given `p % 12 = 1`, `p.Prime`, and `p ≠ 13`. -/
private lemma p_ge_37 {p : ℕ} (hp : p.Prime) (hp12 : p % 12 = 1) (h13 : p ≠ 13) : 37 ≤ p := by
  have h2 := hp.two_le
  by_contra hlt; push Not at hlt
  have : p = 13 ∨ p = 25 := by omega
  rcases this with rfl | rfl
  · exact h13 rfl
  · exact (by norm_num : ¬ Nat.Prime 25) hp

/-- Single-prime step: optionally insert `r` into `S` if `r ∈ n.primeFactors \ S`. -/
private lemma step_insert_prime {n r e : ℕ} {S : Finset ℕ} {base rat : ℝ}
    (hS : S ⊆ n.primeFactors)
    (hb : base ≤ ∏ q ∈ S, (q : ℝ) ^ n.factorization q)
    (hr : ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat)
    (hre : r ∈ n.primeFactors → e ≤ n.factorization r)
    (hr2 : 2 ≤ r) (hbn : 0 ≤ base) (hrn : 0 ≤ rat) :
    ∃ (S' : Finset ℕ) (b : Bool),
      S ⊆ S' ∧ S' ⊆ insert r S ∧ S' ⊆ n.primeFactors ∧ (r ∈ n.primeFactors → r ∈ S') ∧
      (b = true → r ∉ S) ∧
      base * (if b then (r : ℝ) ^ e else 1) ≤ ∏ q ∈ S', (q : ℝ) ^ n.factorization q ∧
      ∏ q ∈ S', ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat * (if b then (r : ℝ) / ((r : ℝ) - 1) else 1) := by
  by_cases hmem : r ∈ n.primeFactors
  · by_cases hmemS : r ∈ S
    · exact ⟨S, false, Subset.rfl, Finset.subset_insert _ _, hS, fun _ => hmemS, by simp,
        by simpa using hb, by simpa using hr⟩
    · refine ⟨insert r S, true, Finset.subset_insert _ _, Subset.rfl, Finset.insert_subset hmem hS,
        fun _ => Finset.mem_insert_self _ _, fun _ => hmemS, ?_, ?_⟩
      · simp only [↓reduceIte]
        rw [Finset.prod_insert hmemS, mul_comm base _]
        have hpe : (r : ℝ) ^ e ≤ (r : ℝ) ^ n.factorization r :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ r)) (hre hmem)
        exact mul_le_mul hpe hb hbn (pow_nonneg (Nat.cast_nonneg r) _)
      · simp only [↓reduceIte]
        rw [Finset.prod_insert hmemS, mul_comm rat _]
        have hr_pos : (0 : ℝ) ≤ (r : ℝ) / ((r : ℝ) - 1) := by
          have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
          exact (div_pos (by linarith) (by linarith)).le
        have hS_nn : (0 : ℝ) ≤ ∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1)) :=
          Finset.prod_nonneg fun q hq => by
            have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hq)).two_le
            exact (div_pos (by linarith) (by linarith)).le
        exact mul_le_mul le_rfl hr hS_nn hr_pos
  · exact ⟨S, false, Subset.rfl, Finset.subset_insert _ _, hS, fun h => (hmem h).elim, by simp,
      by simpa using hb, by simpa using hr⟩

/-- Master closer for Case 2 (`5 ∣ n ∧ ¬ 7 ∣ n`). -/
private lemma close_no7_via_191 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (h7 : ¬ 7 ∣ n)
    (hp : p ∈ n.primeFactors) (hp12 : p % 12 = 1) (hpo : Odd (n.factorization p))
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ n.primeFactors) (hpS₀ : p ∉ S₀) (h5S : 5 ∈ S₀)
    {base₀ : ℝ} (hb₀ : base₀ ≤ ∏ q ∈ S₀, (q : ℝ) ^ n.factorization q) (hbn₀ : 0 ≤ base₀)
    {rat₀ : ℝ} (hr₀ : ∏ q ∈ S₀, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat₀) (hr₀_pos : 0 < rat₀)
    (hcheck : ∀ (b11 b13 b17 : Bool),
      (b11 = true → 11 ∉ S₀) → (b13 = true → 13 ∉ S₀) → (b17 = true → 17 ∉ S₀) →
      (B : ℝ) <
        (base₀ * (if b11 then (11 : ℝ) ^ 4 else 1) *
                 (if b13 then (13 : ℝ) ^ 4 else 1) *
                 (if b17 then (17 : ℝ) ^ 2 else 1) * 37) *
        (2 * 36 / (37 * (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                                (if b13 then (13 : ℝ) / 12 else 1) *
                                (if b17 then (17 : ℝ) / 16 else 1)))) ^ 191) :
    B < n := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne13 : p ≠ 13 := seven_mem_of_p_eq_13 hn hperf hp hpo h7
  have hp37 : 37 ≤ p := p_ge_37 hpp hp12 hp_ne13
  have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
  have hp_ne17 : p ≠ 17 := by intro h; subst h; norm_num at hp12
  have he11 : 11 ∈ n.primeFactors → 4 ≤ n.factorization 11 := by
    intro h11
    have ⟨he, hg2, _⟩ := hp_spec 11 h11 hp_ne11.symm
    by_contra hlt; push Not at hlt
    have heq2 : n.factorization 11 = 2 := by rcases he with ⟨k, hk⟩; omega
    have h7d : 7 ∣ σ 1 (11 ^ 2) := by rw [sigma_pp_eq (by norm_num)]; norm_num
    exact h7 (Nat.dvd_of_mem_primeFactors (prime_mem_of_dvd_pp hn hperf h11 heq2 (by norm_num) (by norm_num) h7d))
  have he13 : 13 ∈ n.primeFactors → 4 ≤ n.factorization 13 := fun h13 =>
    ((hp_spec 13 h13 hp_ne13.symm).2.2 (by norm_num)).1
  have he17 : 17 ∈ n.primeFactors → 2 ≤ n.factorization 17 := fun h17 =>
    (hp_spec 17 h17 hp_ne17.symm).2.1
  have he23 : 23 ∈ n.primeFactors → 4 ≤ n.factorization 23 := by
    intro h23
    have ⟨he, hg2, _⟩ := hp_spec 23 h23 (by intro h; subst h; norm_num at hp12)
    by_contra hlt; push Not at hlt
    have heq2 : n.factorization 23 = 2 := by rcases he with ⟨k, hk⟩; omega
    have h7d : 7 ∣ σ 1 (23 ^ 2) := by rw [sigma_pp_eq (by norm_num)]; norm_num
    exact h7 (Nat.dvd_of_mem_primeFactors (prime_mem_of_dvd_pp hn hperf h23 heq2 (by norm_num) (by norm_num) h7d))
  obtain ⟨S1, b11, h01, hsub1, hS1, hm11, hb11_n, hB1, hR1⟩ :=
    step_insert_prime hS₀ hb₀ hr₀ he11 (by norm_num) hbn₀ hr₀_pos.le
  obtain ⟨S2, b13, h12, hsub2, hS2, hm13, hb13_n, hB2, hR2⟩ :=
    step_insert_prime hS1 hB1 hR1 he13 (by norm_num) (by cases b11 <;> positivity) (by cases b11 <;> positivity)
  obtain ⟨S3, b17, h23, hsub3, hS3, hm17, hb17_n, hB3, hR3⟩ :=
    step_insert_prime hS2 hB2 hR2 he17 (by norm_num) (by cases b11 <;> cases b13 <;> positivity)
      (by cases b11 <;> cases b13 <;> positivity)
  have hpS1 : p ∉ S1 := fun h => by
    rcases Finset.mem_insert.mp (hsub1 h) with rfl | h0
    · exact hp_ne11 rfl
    · exact hpS₀ h0
  have hpS2 : p ∉ S2 := fun h => by
    rcases Finset.mem_insert.mp (hsub2 h) with rfl | h1
    · exact hp_ne13 rfl
    · exact hpS1 h1
  have hpS3 : p ∉ S3 := fun h => by
    rcases Finset.mem_insert.mp (hsub3 h) with rfl | h2
    · exact hp_ne17 rfl
    · exact hpS2 h2
  have hB3' : (base₀ * (if b11 then (11 : ℝ) ^ 4 else 1) *
                      (if b13 then (13 : ℝ) ^ 4 else 1) *
                      (if b17 then (17 : ℝ) ^ 2 else 1)) ≤ ∏ q ∈ S3, (q : ℝ) ^ n.factorization q := by
    have heq : (base₀ * (if b11 then (11 : ℝ) ^ 4 else 1) *
                        (if b13 then (13 : ℝ) ^ 4 else 1) *
                        (if b17 then (17 : ℝ) ^ 2 else 1)) =
        (base₀ * (if b11 then ((11 : ℕ) : ℝ) ^ 4 else 1) *
                 (if b13 then ((13 : ℕ) : ℝ) ^ 4 else 1) *
                 (if b17 then ((17 : ℕ) : ℝ) ^ 2 else 1)) := by
      cases b11 <;> cases b13 <;> cases b17 <;> simp
    rw [heq]; exact hB3
  have hR3' : ∏ q ∈ S3, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
              (if b13 then (13 : ℝ) / 12 else 1) *
              (if b17 then (17 : ℝ) / 16 else 1)) := by
    have heq : (rat₀ * (if b11 then ((11 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) else 1) *
                       (if b13 then ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) else 1) *
                       (if b17 then ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) else 1)) =
        (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                (if b13 then (13 : ℝ) / 12 else 1) *
                (if b17 then (17 : ℝ) / 16 else 1)) := by
      cases b11 <;> cases b13 <;> cases b17 <;> simp <;> norm_num
    rw [← heq]; exact hR3
  exact gt_B_of_bound_191 hn hperf hodd h3 hp hp_spec hS3 hpS3 hp37 (by norm_num)
    (fun r hrm hrS _ =>
      ⟨fun h => hrS (h ▸ h23 (h12 (h01 h5S))),
       fun h => h7 (h ▸ Nat.dvd_of_mem_primeFactors hrm),
       fun h => hrS (h ▸ h23 (h12 (hm11 (h ▸ hrm)))),
       fun h => hrS (h ▸ h23 (hm13 (h ▸ hrm))),
       fun h => hrS (h ▸ hm17 (h ▸ hrm)),
       fun h => by subst h; exact he23 hrm⟩)
    hB3' hR3' (by cases b11 <;> cases b13 <;> cases b17 <;> positivity)
    (by
      have h := hcheck b11 b13 b17 hb11_n (fun h hS => hb13_n h (h01 hS)) (fun h hS => hb17_n h (h12 (h01 hS)))
      have heq1 : (2 : ℝ) * (((37 : ℕ) : ℝ) - 1) = 2 * 36 := by norm_num
      have heq2 : ((37 : ℕ) : ℝ) = (37 : ℝ) := by norm_num
      rwa [heq1, heq2])

/-- Master closer for Case 3 (`5 ∣ n ∧ 7 ∣ n`), handling all subsets of `{11, 13, 17, 23}`
and both `p = 13` and `p ≠ 13`. -/
private lemma close_with7_via_191 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    (hp : p ∈ n.primeFactors) (hp12 : p % 12 = 1)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ n.primeFactors) (hpS₀ : p ∉ S₀) (h5S : 5 ∈ S₀) (h7S : 7 ∈ S₀)
    {base₀ : ℝ} (hb₀ : base₀ ≤ ∏ q ∈ S₀, (q : ℝ) ^ n.factorization q) (hbn₀ : 0 ≤ base₀)
    {rat₀ : ℝ} (hr₀ : ∏ q ∈ S₀, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat₀) (hr₀_pos : 0 < rat₀)
    (hcheck : ∀ (b11 b17 b23 : Bool),
      (b11 = true → 11 ∉ S₀) → (b17 = true → 17 ∉ S₀) → (b23 = true → 23 ∉ S₀) →
      let base1 := base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                           (if b17 then (17 : ℝ) ^ 2 else 1) *
                           (if b23 then (23 : ℝ) ^ 2 else 1)
      let rat1 := rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                         (if b17 then (17 : ℝ) / 16 else 1) *
                         (if b23 then (23 : ℝ) / 22 else 1)
      ((B : ℝ) < (base1 * 13) * (2 * 12 / (13 * rat1)) ^ 191) ∧
      ((B : ℝ) < (base1 * 13) * (2 / (rat1 * (13 / 12))) ^ 191) ∧
      ((B : ℝ) < (base1 * 13 ^ 4 * 37) * (2 * 36 / (37 * (rat1 * (13 / 12)))) ^ 191)) :
    B < n := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp13_ge : 13 ≤ p := p_ge_13 hpp hp12
  have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
  have hp_ne17 : p ≠ 17 := by intro h; subst h; norm_num at hp12
  have hp_ne23 : p ≠ 23 := by intro h; subst h; norm_num at hp12
  have he11 : 11 ∈ n.primeFactors → 2 ≤ n.factorization 11 := fun h => (hp_spec 11 h hp_ne11.symm).2.1
  have he17 : 17 ∈ n.primeFactors → 2 ≤ n.factorization 17 := fun h => (hp_spec 17 h hp_ne17.symm).2.1
  have he23 : 23 ∈ n.primeFactors → 2 ≤ n.factorization 23 := fun h => (hp_spec 23 h hp_ne23.symm).2.1
  obtain ⟨S1, b11, h01, hsub1, hS1, hm11, hb11_n, hB1, hR1⟩ :=
    step_insert_prime hS₀ hb₀ hr₀ he11 (by norm_num) hbn₀ hr₀_pos.le
  obtain ⟨S2, b17, h12, hsub2, hS2, hm17, hb17_n, hB2, hR2⟩ :=
    step_insert_prime hS1 hB1 hR1 he17 (by norm_num) (by cases b11 <;> positivity) (by cases b11 <;> positivity)
  obtain ⟨S3, b23, h23, hsub3, hS3, hm23, hb23_n, hB3, hR3⟩ :=
    step_insert_prime hS2 hB2 hR2 he23 (by norm_num) (by cases b11 <;> cases b17 <;> positivity)
      (by cases b11 <;> cases b17 <;> positivity)
  have hpS1 : p ∉ S1 := fun h => by
    rcases Finset.mem_insert.mp (hsub1 h) with rfl | h0
    · exact hp_ne11 rfl
    · exact hpS₀ h0
  have hpS2 : p ∉ S2 := fun h => by
    rcases Finset.mem_insert.mp (hsub2 h) with rfl | h1
    · exact hp_ne17 rfl
    · exact hpS1 h1
  have hpS3 : p ∉ S3 := fun h => by
    rcases Finset.mem_insert.mp (hsub3 h) with rfl | h2
    · exact hp_ne23 rfl
    · exact hpS2 h2
  have hchk := hcheck b11 b17 b23 hb11_n (fun h hS => hb17_n h (h01 hS)) (fun h hS => hb23_n h (h12 (h01 hS)))
  have hR3_norm : ∏ q ∈ S3, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
             (if b17 then (17 : ℝ) / 16 else 1) *
             (if b23 then (23 : ℝ) / 22 else 1) := by
    have heq : rat₀ * (if b11 then ((11 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) else 1) *
                      (if b17 then ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) else 1) *
                      (if b23 then ((23 : ℕ) : ℝ) / (((23 : ℕ) : ℝ) - 1) else 1) =
        rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
               (if b17 then (17 : ℝ) / 16 else 1) *
               (if b23 then (23 : ℝ) / 22 else 1) := by
      cases b11 <;> cases b17 <;> cases b23 <;> simp <;> norm_num
    rw [← heq]; exact hR3
  have hB3_norm : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                           (if b17 then (17 : ℝ) ^ 2 else 1) *
                           (if b23 then (23 : ℝ) ^ 2 else 1)) ≤
      ∏ q ∈ S3, (q : ℝ) ^ n.factorization q := by
    have heq : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                        (if b17 then (17 : ℝ) ^ 2 else 1) *
                        (if b23 then (23 : ℝ) ^ 2 else 1)) =
        (base₀ * (if b11 then ((11 : ℕ) : ℝ) ^ 2 else 1) *
                 (if b17 then ((17 : ℕ) : ℝ) ^ 2 else 1) *
                 (if b23 then ((23 : ℕ) : ℝ) ^ 2 else 1)) := by
      cases b11 <;> cases b17 <;> cases b23 <;> simp
    rw [heq]; exact hB3
  -- Split on whether 13 ∈ n.primeFactors
  by_cases h13 : 13 ∈ n.primeFactors
  · by_cases hp13 : p = 13
    · set U := insert 13 S3
      have h13S3 : 13 ∉ S3 := hp13 ▸ hpS3
      have hU : U ⊆ n.primeFactors := Finset.insert_subset h13 hS3
      have hmain := bound_from_set hn hperf hodd h3 hp_spec hU fun r hrm hrU =>
        ⟨fun h => hrU (h ▸ hp13 ▸ Finset.mem_insert_self 13 S3),
         fun h => hrU (h ▸ Finset.mem_insert_of_mem (h23 (h12 (h01 h5S)))),
         fun h => hrU (h ▸ Finset.mem_insert_of_mem (h23 (h12 (h01 h7S)))),
         fun h => hrU (h ▸ Finset.mem_insert_of_mem (h23 (h12 (hm11 (h ▸ hrm))))),
         fun h => hrU (h ▸ Finset.mem_insert_self 13 S3),
         fun h => hrU (h ▸ Finset.mem_insert_of_mem (h23 (hm17 (h ▸ hrm)))),
         fun h => (hrU (h ▸ Finset.mem_insert_of_mem (hm23 (h ▸ hrm)))).elim⟩
      have hval : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                           (if b17 then (17 : ℝ) ^ 2 else 1) *
                           (if b23 then (23 : ℝ) ^ 2 else 1)) * 13 ≤
          ∏ q ∈ U, (q : ℝ) ^ n.factorization q := by
        rw [Finset.prod_insert h13S3, mul_comm _ (13 : ℝ)]
        have hpe : (13 : ℝ) ≤ (13 : ℝ) ^ n.factorization 13 := by
          have := factorization_pos_of_mem (by omega) h13
          calc (13 : ℝ) = (13 : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (13 : ℝ) ^ n.factorization 13 := pow_le_pow_right₀ (by norm_num) this
        exact mul_le_mul hpe hB3_norm (by cases b11 <;> cases b17 <;> cases b23 <;> positivity) (by positivity)
      have hrat : ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) ≤
          (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                  (if b17 then (17 : ℝ) / 16 else 1) *
                  (if b23 then (23 : ℝ) / 22 else 1)) * (13 / 12) := by
        rw [Finset.prod_insert h13S3, mul_comm _ ((13 : ℝ) / 12)]
        have h13r : ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) = 13 / 12 := by norm_num
        rw [h13r]
        exact mul_le_mul le_rfl hR3_norm (Finset.prod_nonneg fun q hq => by
          have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS3 hq)).two_le
          exact (div_pos (by linarith) (by linarith)).le) (by norm_num)
      have hdiv_pos : (0 : ℝ) < ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) :=
        Finset.prod_pos fun q hq => by
          have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hU hq)).two_le
          exact div_pos (by linarith) (by linarith)
      have hdiv : (2 : ℝ) / ((rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                                     (if b17 then (17 : ℝ) / 16 else 1) *
                                     (if b23 then (23 : ℝ) / 22 else 1)) * (13 / 12)) ≤
          (2 : ℝ) / ∏ q ∈ U, ((q : ℝ) / ((q : ℝ) - 1)) :=
        div_le_div_of_nonneg_left (by norm_num) hdiv_pos hrat
      have hlt : (B : ℝ) < (n : ℝ) := lt_of_lt_of_le hchk.2.1 <| (mul_le_mul hval
        (pow_le_pow_left₀ (by cases b11 <;> cases b17 <;> cases b23 <;> positivity) hdiv 191)
        (by cases b11 <;> cases b17 <;> cases b23 <;> positivity)
        (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _)).trans hmain
      exact_mod_cast hlt
    · have hp37 : 37 ≤ p := p_ge_37 hpp hp12 hp13
      have he13 : 4 ≤ n.factorization 13 := ((hp_spec 13 h13 (Ne.symm hp13)).2.2 (by norm_num)).1
      by_cases h13S3 : 13 ∈ S3
      · exact gt_B_of_bound_191 hn hperf hodd h3 hp hp_spec hS3 hpS3 hp13_ge (by norm_num)
          (fun r hrm hrS _ =>
            ⟨fun h => hrS (h ▸ h23 (h12 (h01 h5S))),
             fun h => hrS (h ▸ h23 (h12 (h01 h7S))),
             fun h => hrS (h ▸ h23 (h12 (hm11 (h ▸ hrm)))),
             fun h => hrS (h ▸ h13S3),
             fun h => hrS (h ▸ h23 (hm17 (h ▸ hrm))),
             fun h => (hrS (h ▸ hm23 (h ▸ hrm))).elim⟩)
          hB3_norm hR3_norm (by cases b11 <;> cases b17 <;> cases b23 <;> positivity)
          (by
            have h := hchk.1
            have heq1 : (2 : ℝ) * (((13 : ℕ) : ℝ) - 1) = 2 * 12 := by norm_num
            have heq2 : ((13 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
            rwa [heq1, heq2])
      · set S4 := insert 13 S3
        have hS4 : S4 ⊆ n.primeFactors := Finset.insert_subset h13 hS3
        have hpS4 : p ∉ S4 := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h3; exact hp13 rfl; exact hpS3 h3
        have hB4 : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                            (if b17 then (17 : ℝ) ^ 2 else 1) *
                            (if b23 then (23 : ℝ) ^ 2 else 1)) * 13 ^ 4 ≤
            ∏ q ∈ S4, (q : ℝ) ^ n.factorization q := by
          rw [Finset.prod_insert h13S3, mul_comm _ ((13 : ℝ) ^ 4)]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) he13) hB3_norm
            (by cases b11 <;> cases b17 <;> cases b23 <;> positivity) (by positivity)
        have hR4 : ∏ q ∈ S4, ((q : ℝ) / ((q : ℝ) - 1)) ≤
            (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                    (if b17 then (17 : ℝ) / 16 else 1) *
                    (if b23 then (23 : ℝ) / 22 else 1)) * (13 / 12) := by
          rw [Finset.prod_insert h13S3, mul_comm _ ((13 : ℝ) / 12)]
          have h13r : ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) = 13 / 12 := by norm_num
          rw [h13r]
          exact mul_le_mul le_rfl hR3_norm (Finset.prod_nonneg fun q hq => by
            have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS3 hq)).two_le
            exact (div_pos (by linarith) (by linarith)).le) (by norm_num)
        exact gt_B_of_bound_191 hn hperf hodd h3 hp hp_spec hS4 hpS4 hp37 (by norm_num)
          (fun r hrm hrS _ =>
            ⟨fun h => hrS (h ▸ Finset.mem_insert_of_mem (h23 (h12 (h01 h5S)))),
             fun h => hrS (h ▸ Finset.mem_insert_of_mem (h23 (h12 (h01 h7S)))),
             fun h => hrS (h ▸ Finset.mem_insert_of_mem (h23 (h12 (hm11 (h ▸ hrm))))),
             fun h => hrS (h ▸ Finset.mem_insert_self 13 S3),
             fun h => hrS (h ▸ Finset.mem_insert_of_mem (h23 (hm17 (h ▸ hrm)))),
             fun h => (hrS (h ▸ Finset.mem_insert_of_mem (hm23 (h ▸ hrm)))).elim⟩)
          hB4 hR4 (by cases b11 <;> cases b17 <;> cases b23 <;> positivity)
          (by
            have h := hchk.2.2
            have heq1 : (2 : ℝ) * (((37 : ℕ) : ℝ) - 1) = 2 * 36 := by norm_num
            have heq2 : ((37 : ℕ) : ℝ) = (37 : ℝ) := by norm_num
            rwa [heq1, heq2])
  · exact gt_B_of_bound_191 hn hperf hodd h3 hp hp_spec hS3 hpS3 hp13_ge (by norm_num)
      (fun r hrm hrS _ =>
        ⟨fun h => hrS (h ▸ h23 (h12 (h01 h5S))),
         fun h => hrS (h ▸ h23 (h12 (h01 h7S))),
         fun h => hrS (h ▸ h23 (h12 (hm11 (h ▸ hrm)))),
         fun h => h13 (h ▸ hrm),
         fun h => hrS (h ▸ h23 (hm17 (h ▸ hrm))),
         fun h => (hrS (h ▸ hm23 (h ▸ hrm))).elim⟩)
      hB3_norm hR3_norm (by cases b11 <;> cases b17 <;> cases b23 <;> positivity)
          (by
            have h := hchk.1
            have heq1 : (2 : ℝ) * (((13 : ℕ) : ℝ) - 1) = 2 * 12 := by norm_num
            have heq2 : ((13 : ℕ) : ℝ) = (13 : ℝ) := by norm_num
            rwa [heq1, heq2])

/-- Master closer for Case 3 when `p ∈ U₀` (so every prime outside `U₀` is automatically non-special). -/
private lemma close_with7_sp_in {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2))
    {U₀ : Finset ℕ} (hU₀ : U₀ ⊆ n.primeFactors) (hpU₀ : p ∈ U₀) (h5U : 5 ∈ U₀) (h7U : 7 ∈ U₀)
    (hp_gt23 : 23 < p)
    {base₀ : ℝ} (hb₀ : base₀ ≤ ∏ q ∈ U₀, (q : ℝ) ^ n.factorization q) (hbn₀ : 0 ≤ base₀)
    {rat₀ : ℝ} (hr₀ : ∏ q ∈ U₀, ((q : ℝ) / ((q : ℝ) - 1)) ≤ rat₀) (hr₀_pos : 0 < rat₀)
    (hcheck : ∀ (b11 b13 b17 b23 : Bool),
      (b11 = true → 11 ∉ U₀) → (b13 = true → 13 ∉ U₀) →
      (b17 = true → 17 ∉ U₀) → (b23 = true → 23 ∉ U₀) →
      (B : ℝ) <
        (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                 (if b13 then (13 : ℝ) ^ 4 else 1) *
                 (if b17 then (17 : ℝ) ^ 2 else 1) *
                 (if b23 then (23 : ℝ) ^ 2 else 1)) *
        (2 / (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                     (if b13 then (13 : ℝ) / 12 else 1) *
                     (if b17 then (17 : ℝ) / 16 else 1) *
                     (if b23 then (23 : ℝ) / 22 else 1))) ^ 191) :
    B < n := by
  have he11 : 11 ∈ n.primeFactors → 2 ≤ n.factorization 11 := fun h => (hp_spec 11 h (by omega)).2.1
  have he13 : 13 ∈ n.primeFactors → 4 ≤ n.factorization 13 := fun h => ((hp_spec 13 h (by omega)).2.2 (by norm_num)).1
  have he17 : 17 ∈ n.primeFactors → 2 ≤ n.factorization 17 := fun h => (hp_spec 17 h (by omega)).2.1
  have he23 : 23 ∈ n.primeFactors → 2 ≤ n.factorization 23 := fun h => (hp_spec 23 h (by omega)).2.1
  obtain ⟨U1, b11, h01, _, hU1, hm11, hb11_n, hB1, hR1⟩ :=
    step_insert_prime hU₀ hb₀ hr₀ he11 (by norm_num) hbn₀ hr₀_pos.le
  obtain ⟨U2, b13, h12, _, hU2, hm13, hb13_n, hB2, hR2⟩ :=
    step_insert_prime hU1 hB1 hR1 he13 (by norm_num) (by cases b11 <;> positivity) (by cases b11 <;> positivity)
  obtain ⟨U3, b17, h23, _, hU3, hm17, hb17_n, hB3, hR3⟩ :=
    step_insert_prime hU2 hB2 hR2 he17 (by norm_num) (by cases b11 <;> cases b13 <;> positivity)
      (by cases b11 <;> cases b13 <;> positivity)
  obtain ⟨U4, b23, h34, _, hU4, hm23, hb23_n, hB4, hR4⟩ :=
    step_insert_prime hU3 hB3 hR3 he23 (by norm_num)
      (by cases b11 <;> cases b13 <;> cases b17 <;> positivity)
      (by cases b11 <;> cases b13 <;> cases b17 <;> positivity)
  have hmain := bound_from_set hn hperf hodd h3 hp_spec hU4 fun r hrm hrU =>
    ⟨fun h => hrU (h ▸ h34 (h23 (h12 (h01 hpU₀)))),
     fun h => hrU (h ▸ h34 (h23 (h12 (h01 h5U)))),
     fun h => hrU (h ▸ h34 (h23 (h12 (h01 h7U)))),
     fun h => hrU (h ▸ h34 (h23 (h12 (hm11 (h ▸ hrm))))),
     fun h => hrU (h ▸ h34 (h23 (hm13 (h ▸ hrm)))),
     fun h => hrU (h ▸ h34 (hm17 (h ▸ hrm))),
     fun h => (hrU (h ▸ hm23 (h ▸ hrm))).elim⟩
  have hrat_pos : (0 : ℝ) < ∏ q ∈ U4, ((q : ℝ) / ((q : ℝ) - 1)) :=
    Finset.prod_pos fun q hq => by
      have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hU4 hq)).two_le
      exact div_pos (by linarith) (by linarith)
  have hB4' : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                      (if b13 then (13 : ℝ) ^ 4 else 1) *
                      (if b17 then (17 : ℝ) ^ 2 else 1) *
                      (if b23 then (23 : ℝ) ^ 2 else 1)) ≤ ∏ q ∈ U4, (q : ℝ) ^ n.factorization q := by
    have heq : (base₀ * (if b11 then (11 : ℝ) ^ 2 else 1) *
                        (if b13 then (13 : ℝ) ^ 4 else 1) *
                        (if b17 then (17 : ℝ) ^ 2 else 1) *
                        (if b23 then (23 : ℝ) ^ 2 else 1)) =
        (base₀ * (if b11 then ((11 : ℕ) : ℝ) ^ 2 else 1) *
                 (if b13 then ((13 : ℕ) : ℝ) ^ 4 else 1) *
                 (if b17 then ((17 : ℕ) : ℝ) ^ 2 else 1) *
                 (if b23 then ((23 : ℕ) : ℝ) ^ 2 else 1)) := by
      cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> simp
    rw [heq]; exact hB4
  have hR4' : ∏ q ∈ U4, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
              (if b13 then (13 : ℝ) / 12 else 1) *
              (if b17 then (17 : ℝ) / 16 else 1) *
              (if b23 then (23 : ℝ) / 22 else 1)) := by
    have heq : (rat₀ * (if b11 then ((11 : ℕ) : ℝ) / (((11 : ℕ) : ℝ) - 1) else 1) *
                       (if b13 then ((13 : ℕ) : ℝ) / (((13 : ℕ) : ℝ) - 1) else 1) *
                       (if b17 then ((17 : ℕ) : ℝ) / (((17 : ℕ) : ℝ) - 1) else 1) *
                       (if b23 then ((23 : ℕ) : ℝ) / (((23 : ℕ) : ℝ) - 1) else 1)) =
        (rat₀ * (if b11 then (11 : ℝ) / 10 else 1) *
                (if b13 then (13 : ℝ) / 12 else 1) *
                (if b17 then (17 : ℝ) / 16 else 1) *
                (if b23 then (23 : ℝ) / 22 else 1)) := by
      cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> simp <;> norm_num
    rw [← heq]; exact hR4
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hrat_pos hR4'
  have hchk := hcheck b11 b13 b17 b23 hb11_n
    (fun h hS => hb13_n h (h01 hS))
    (fun h hS => hb17_n h (h12 (h01 hS)))
    (fun h hS => hb23_n h (h23 (h12 (h01 hS))))
  have hlt : (B : ℝ) < (n : ℝ) := lt_of_lt_of_le hchk <|
    (mul_le_mul hB4'
      (pow_le_pow_left₀ (by cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> positivity) hdiv 191)
      (by cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> positivity)
      (Finset.prod_nonneg fun q _ => pow_nonneg (Nat.cast_nonneg q) _)).trans hmain
  exact_mod_cast hlt

/-! ### Part 7: Case 2 (`5 ∣ n ∧ ¬ 7 ∣ n`) and Case 3 (`5 ∣ n ∧ 7 ∣ n`) -/

private lemma case_dvd5_not_dvd7 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (h5 : 5 ∣ n) (h7 : ¬ 7 ∣ n)
    (hp : p ∈ n.primeFactors) (hp12 : p % 12 = 1) (hpo : Odd (n.factorization p))
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2)) : B < n := by
  have hm5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, by omega⟩
  have hp_ne5 : p ≠ 5 := by intro h; subst h; norm_num at hp12
  have ⟨he5, hg5, _⟩ := hp_spec 5 hm5 hp_ne5.symm
  -- Split e_5 = 2, 4, 6, 8, ≥ 10
  by_cases h5_2 : n.factorization 5 = 2
  · have h31 : 31 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
    have ⟨he31, _, hm31⟩ := hp_spec 31 h31 hp_ne31.symm
    have hg31 : 4 ≤ n.factorization 31 := (hm31 (by norm_num)).1
    by_cases h31_4 : n.factorization 31 = 4
    · have h11 : 11 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have h17351 : 17351 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
      have hp_ne17351 : p ≠ 17351 := by intro h; subst h; norm_num at hp12
      have he11 : 4 ≤ n.factorization 11 := by
        have ⟨he, hg, _⟩ := hp_spec 11 h11 hp_ne11.symm
        by_contra hlt; push Not at hlt
        have heq2 : n.factorization 11 = 2 := by rcases he with ⟨k, hk⟩; omega
        exact h7 (Nat.dvd_of_mem_primeFactors (prime_mem_of_dvd_pp hn hperf h11 heq2 (by norm_num) (by norm_num)
          (by rw [sigma_pp_eq (by norm_num)]; norm_num)))
      have hg17351 : 2 ≤ n.factorization 17351 := (hp_spec 17351 h17351 hp_ne17351.symm).2.1
      set S₀ : Finset ℕ := {5, 31, 11, 17351}
      refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
        (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
        (by simp [S₀, hp_ne5, hp_ne31, hp_ne11, hp_ne17351]) (by simp [S₀])
        (base₀ := (5 ^ 2 * 31 ^ 4 * 11 ^ 4 * 17351 ^ 2 : ℝ)) ?_ (by positivity)
        (rat₀ := (1421 / 1000 : ℝ)) ?_ (by positivity) ?_
      · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
        exact_mod_cast (show 5 ^ 2 * 31 ^ 4 * 11 ^ 4 * 17351 ^ 2 ≤
          5 ^ n.factorization 5 * (31 ^ n.factorization 31 * (11 ^ n.factorization 11 * 17351 ^ n.factorization 17351)) by
            rw [h5_2, h31_4]; nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) he11,
              Nat.pow_le_pow_right (by norm_num : 1 ≤ 17351) hg17351])
      · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
      · intro b11 b13 b17 hnb11 _ _
        cases b11
        · cases b13 <;> cases b17 <;> norm_num [B]
        · exact (hnb11 rfl (by simp [S₀])).elim
    · have hg31_6 : 6 ≤ n.factorization 31 := by rcases he31 with ⟨k, hk⟩; omega
      set S₀ : Finset ℕ := {5, 31}
      refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
        (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl <;> assumption)
        (by simp [S₀, hp_ne5, hp_ne31]) (by simp [S₀])
        (base₀ := (5 ^ 2 * 31 ^ 6 : ℝ)) ?_ (by positivity)
        (rat₀ := (323 / 250 : ℝ)) ?_ (by positivity) ?_
      · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 31) hg31_6
        rw [h5_2]; linarith
      · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
      · intro b11 b13 b17 _ _ _
        cases b11 <;> cases b13 <;> cases b17 <;> norm_num [B]
  · by_cases h5_4 : n.factorization 5 = 4
    · have h11 : 11 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have h71 : 71 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
      have hp_ne71 : p ≠ 71 := by intro h; subst h; norm_num at hp12
      have ⟨he11, _, _⟩ := hp_spec 11 h11 hp_ne11.symm
      have hg11 : 4 ≤ n.factorization 11 := by
        by_contra hlt; push Not at hlt
        have heq2 : n.factorization 11 = 2 := by rcases he11 with ⟨k, hk⟩; omega
        exact h7 (Nat.dvd_of_mem_primeFactors (prime_mem_of_dvd_pp hn hperf h11 heq2 (by norm_num) (by norm_num)
          (by rw [sigma_pp_eq (by norm_num)]; norm_num)))
      have hg71 : 2 ≤ n.factorization 71 := (hp_spec 71 h71 hp_ne71.symm).2.1
      by_cases h11_4 : n.factorization 11 = 4
      · have h3221 : 3221 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf h11 h11_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne3221 : p ≠ 3221 := by intro h; subst h; norm_num at hp12
        have hg3221 : 2 ≤ n.factorization 3221 := (hp_spec 3221 h3221 hp_ne3221.symm).2.1
        set S₀ : Finset ℕ := {5, 11, 71, 3221}
        refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
          (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
          (by simp [S₀, hp_ne5, hp_ne11, hp_ne71, hp_ne3221]) (by simp [S₀])
          (base₀ := (5 ^ 4 * 11 ^ 4 * 71 ^ 2 * 3221 ^ 2 : ℝ)) ?_ (by positivity)
          (rat₀ := (349 / 250 : ℝ)) ?_ (by positivity) ?_
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
          exact_mod_cast (show 5 ^ 4 * 11 ^ 4 * 71 ^ 2 * 3221 ^ 2 ≤
            5 ^ n.factorization 5 * (11 ^ n.factorization 11 * (71 ^ n.factorization 71 * 3221 ^ n.factorization 3221)) by
              rw [h5_4, h11_4]; nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71,
                Nat.pow_le_pow_right (by norm_num : 1 ≤ 3221) hg3221])
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
        · intro b11 b13 b17 hnb11 _ _
          cases b11
          · cases b13 <;> cases b17 <;> norm_num [B]
          · exact (hnb11 rfl (by simp [S₀])).elim
      · have hg11_6 : 6 ≤ n.factorization 11 := by rcases he11 with ⟨k, hk⟩; omega
        set S₀ : Finset ℕ := {5, 11, 71}
        refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
          (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
          (by simp [S₀, hp_ne5, hp_ne11, hp_ne71]) (by simp [S₀])
          (base₀ := (5 ^ 4 * 11 ^ 6 * 71 ^ 2 : ℝ)) ?_ (by positivity)
          (rat₀ := (279 / 200 : ℝ)) ?_ (by positivity) ?_
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
          exact_mod_cast (show 5 ^ 4 * 11 ^ 6 * 71 ^ 2 ≤
            5 ^ n.factorization 5 * (11 ^ n.factorization 11 * 71 ^ n.factorization 71) by
              rw [h5_4]; nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) hg11_6,
                Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71])
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
        · intro b11 b13 b17 hnb11 _ _
          cases b11
          · cases b13 <;> cases b17 <;> norm_num [B]
          · exact (hnb11 rfl (by simp [S₀])).elim
    · by_cases h5_6 : n.factorization 5 = 6
      · have h19531 : 19531 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne19531 : p ≠ 19531 := by intro h; subst h; norm_num at hp12
        have hg19531 : 4 ≤ n.factorization 19531 := ((hp_spec 19531 h19531 hp_ne19531.symm).2.2 (by norm_num)).1
        set S₀ : Finset ℕ := {5, 19531}
        refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
          (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl <;> assumption)
          (by simp [S₀, hp_ne5, hp_ne19531]) (by simp [S₀])
          (base₀ := (5 ^ 6 * 19531 ^ 4 : ℝ)) ?_ (by positivity)
          (rat₀ := (1251 / 1000 : ℝ)) ?_ (by positivity) ?_
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
          exact_mod_cast (show 5 ^ 6 * 19531 ^ 4 ≤ 5 ^ n.factorization 5 * 19531 ^ n.factorization 19531 by
            rw [h5_6]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hg19531))
        · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
        · intro b11 b13 b17 _ _ _
          cases b11 <;> cases b13 <;> cases b17 <;> norm_num [B]
      · by_cases h5_8 : n.factorization 5 = 8
        · have h19 : 19 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have h31 : 31 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne19 : p ≠ 19 := by intro h; subst h; norm_num at hp12
          have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
          have hg19 : 4 ≤ n.factorization 19 := ((hp_spec 19 h19 hp_ne19.symm).2.2 (by norm_num)).1
          have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
          set S₀ : Finset ℕ := {5, 19, 31}
          refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
            (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
            (by simp [S₀, hp_ne5, hp_ne19, hp_ne31]) (by simp [S₀])
            (base₀ := (5 ^ 8 * 19 ^ 4 * 31 ^ 4 : ℝ)) ?_ (by positivity)
            (rat₀ := (341 / 250 : ℝ)) ?_ (by positivity) ?_
          · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
            exact_mod_cast (show 5 ^ 8 * 19 ^ 4 * 31 ^ 4 ≤
              5 ^ n.factorization 5 * (19 ^ n.factorization 19 * 31 ^ n.factorization 31) by
                rw [h5_8]; nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 19) hg19,
                  Nat.pow_le_pow_right (by norm_num : 1 ≤ 31) hg31])
          · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
          · intro b11 b13 b17 _ _ _
            cases b11 <;> cases b13 <;> cases b17 <;> norm_num [B]
        · have hg5_10 : 10 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
          set S₀ : Finset ℕ := {5}
          refine close_no7_via_191 hn hperf hodd h3 h7 hp hp12 hpo hp_spec (S₀ := S₀)
            (by simp [S₀, hm5]) (by simp [S₀, hp_ne5]) (by simp [S₀])
            (base₀ := (5 ^ 10 : ℝ)) ?_ (by positivity) (rat₀ := (5 / 4 : ℝ)) ?_ (by positivity) ?_
          · simp only [S₀, Finset.prod_singleton]
            exact pow_le_pow_right₀ (by norm_num) hg5_10
          · simp only [S₀, Finset.prod_singleton]; norm_num
          · intro b11 b13 b17 _ _ _
            cases b11 <;> cases b13 <;> cases b17 <;> norm_num [B]

private def powMod (a e m : ℕ) : ℕ :=
  if _h : e = 0 then 1 % m
  else
    let r := powMod a (e / 2) m
    let sq := (r * r) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    unfold powMod
    split_ifs with h0 h2
    · subst h0; simp
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
      rw [ih (e / 2) hlt]
      have he : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he, show 2 * (e / 2) = e / 2 + e / 2 by omega, pow_add, Nat.mul_mod]
    · have hlt : e / 2 < e := Nat.div_lt_self (by omega) (by norm_num)
      rw [ih (e / 2) hlt]
      have he : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_add, pow_one, show 2 * (e / 2) = e / 2 + e / 2 by omega, pow_add]
      simp [Nat.mul_mod]

private lemma zmod_pow_ne_one {a e p : ℕ} (h1 : powMod a e p ≠ 1) (h2 : 1 < p) :
    (a : ZMod p) ^ e ≠ 1 := by
  have : Fact (1 < p) := ⟨h2⟩
  intro heq
  have hmod : a ^ e % p = 1 := by
    have := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast] at this
    exact this.trans (ZMod.val_one p)
  rw [powMod_eq, hmod] at h1
  exact h1 rfl

private lemma zmod_pow_eq_one {a e p : ℕ} (h1 : powMod a e p = 1) :
    (a : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow]
  have hmod : a ^ e % p = 1 := by rwa [← powMod_eq]
  rw [← ZMod.natCast_mod, hmod, Nat.cast_one]

/-- Fast Lucas/Pratt certificate for `Nat.Prime 16148168401` (witness `a = 22`,
`16148168400 = 2^4 * 3 * 5^2 * 7 * 13 * 19 * 43 * 181`). -/
private lemma prime_16148168401 : Nat.Prime 16148168401 := by
  refine lucas_primality 16148168401 (22 : ZMod 16148168401)
    (zmod_pow_eq_one (by decide +kernel)) ?_
  intro q hq hqd
  have hfac : 16148168401 - 1 = 2 ^ 4 * 3 * 5 ^ 2 * 7 * 13 * 19 * 43 * 181 := by norm_num
  have hq_mem : q ∈ ({2, 3, 5, 7, 13, 19, 43, 181} : Finset ℕ) := by
    rw [hfac] at hqd
    rcases hq.dvd_mul.mp hqd with h1 | h181
    · rcases hq.dvd_mul.mp h1 with h2 | h43
      · rcases hq.dvd_mul.mp h2 with h3 | h19
        · rcases hq.dvd_mul.mp h3 with h4 | h13
          · rcases hq.dvd_mul.mp h4 with h5 | h7
            · rcases hq.dvd_mul.mp h5 with h6 | h5p
              · rcases hq.dvd_mul.mp h6 with h2p | h3p
                · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2p)]
                · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3p]
              · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5p)]
            · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7]
          · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13]
        · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19]
      · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h43]
    · simp [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h181]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
  rcases hq_mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact zmod_pow_ne_one (by decide +kernel) (by norm_num)

set_option maxHeartbeats 1200000 in
private lemma case_dvd5_dvd7 {n p : ℕ} (hn : 2 ≤ n) (hperf : σ 1 n = 2 * n)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n)
    (hp : p ∈ n.primeFactors) (hp12 : p % 12 = 1)
    (hp_spec : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q ∧
      (q % 3 = 1 → 4 ≤ n.factorization q ∧ n.factorization q % 6 ≠ 2)) : B < n := by
  have hm5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, by omega⟩
  have hm7 : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7, by omega⟩
  have hp_ne5 : p ≠ 5 := by intro h; subst h; norm_num at hp12
  have hp_ne7 : p ≠ 7 := by intro h; subst h; norm_num at hp12
  have ⟨he5, hg5, _⟩ := hp_spec 5 hm5 hp_ne5.symm
  have ⟨he7, _, hm7_3⟩ := hp_spec 7 hm7 hp_ne7.symm
  have ⟨hg7, hne7_mod⟩ := hm7_3 (by norm_num)
  -- Quick bound: if e_7 ≥ 22, then 7^22 ≥ √B
  by_cases hg7_22 : 22 ≤ n.factorization 7
  · exact gt_B_of_pow_ge hn hperf hodd hm7 he7
      ((by norm_num : 1274753452762286300 ≤ 7 ^ 22).trans (Nat.pow_le_pow_right (by norm_num) hg7_22))
  -- Split e_7 ∈ {4, 6, 10, 12, 16, 18} (since 8, 14, 20 fail e % 6 ≠ 2)
  have h7_cases : n.factorization 7 = 4 ∨ n.factorization 7 = 6 ∨ n.factorization 7 = 10 ∨
      n.factorization 7 = 12 ∨ n.factorization 7 = 16 ∨ n.factorization 7 = 18 := by
    rcases he7 with ⟨k, hk⟩; omega
  rcases h7_cases with h7_4 | h7_6 | h7_10 | h7_12 | h7_16 | h7_18
  · -- Branch A: e_7 = 4 → 2801 ∣ n
    have h2801 : 2801 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne2801 : p ≠ 2801 := by intro h; subst h; norm_num at hp12
    have ⟨he2801, hg2801, _⟩ := hp_spec 2801 h2801 hp_ne2801.symm
    by_cases h2801_2 : n.factorization 2801 = 2
    · -- σ(2801^2) = 37 * 43 * 4933
      have h37 : 37 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h2801 h2801_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have h43 : 43 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h2801 h2801_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have h4933 : 4933 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h2801 h2801_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne43 : p ≠ 43 := by intro h; subst h; norm_num at hp12
      have hg43 : 4 ≤ n.factorization 43 := ((hp_spec 43 h43 hp_ne43.symm).2.2 (by norm_num)).1
      -- Helper: at least one of 37, 4933 is non-special, so 37^e37 * 4933^e4933 ≥ 37^4 * 4933
      have h37_4933 : 37 ^ 4 * 4933 ≤ 37 ^ n.factorization 37 * 4933 ^ n.factorization 4933 := by
        by_cases h37p : p = 37
        · have hg4933 : 4 ≤ n.factorization 4933 := ((hp_spec 4933 h4933 (by omega)).2.2 (by norm_num)).1
          have hg37 : 1 ≤ n.factorization 37 := factorization_pos_of_mem (by omega) h37
          have : 37 ^ 4 * 4933 ≤ 37 * 4933 ^ 4 := by norm_num
          exact this.trans (Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by norm_num) hg37)
            (Nat.pow_le_pow_right (by norm_num) hg4933))
        · have hg37 : 4 ≤ n.factorization 37 := ((hp_spec 37 h37 (Ne.symm h37p)).2.2 (by norm_num)).1
          have hg4933 : 1 ≤ n.factorization 4933 := factorization_pos_of_mem (by omega) h4933
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hg37)
            (by simpa using Nat.pow_le_pow_right (by norm_num) hg4933)
      -- Direct closure: split on e_5 = 2, 4, 6, 8, ≥ 10
      by_cases h5_2 : n.factorization 5 = 2
      · have h31 : 31 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
        have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
        have h31_4_or : n.factorization 31 = 4 ∨ 6 ≤ n.factorization 31 := by
          have ⟨he, _, _⟩ := hp_spec 31 h31 hp_ne31.symm; rcases he with ⟨k, hk⟩; omega
        rcases h31_4_or with h31_4 | hg31_6
        · have h11 : 11 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have h17351 : 17351 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
          have hp_ne17351 : p ≠ 17351 := by intro h; subst h; norm_num at hp12
          have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 hp_ne11.symm).2.1
          have hg17351 : 2 ≤ n.factorization 17351 := (hp_spec 17351 h17351 hp_ne17351.symm).2.1
          have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 31, 11, 17351} : Finset ℕ), q ^ n.factorization q ≤ n :=
            prod_pow_le_n (n := n) (by omega)
              (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
              (fun _ _ => le_rfl)
          simp [Finset.prod_insert, Finset.prod_singleton] at hd
          have hbig : 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 31 ^ 4 * 11 ^ 2 * 17351 ^ 2 ≤ n := by
            rw [h5_2, h7_4, h2801_2, h31_4] at hd
            have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
            have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) hg11)
              (Nat.pow_le_pow_right (by norm_num : 1 ≤ 17351) hg17351)
            have h3 := Nat.mul_le_mul_left (5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 31 ^ 4) (Nat.mul_le_mul h1 h2)
            calc 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 31 ^ 4 * 11 ^ 2 * 17351 ^ 2
                = 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 31 ^ 4 * ((43 ^ 4 * (37 ^ 4 * 4933)) * (11 ^ 2 * 17351 ^ 2)) := by ring
              _ ≤ 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 31 ^ 4 *
                  ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                   (11 ^ n.factorization 11 * 17351 ^ n.factorization 17351)) := h3
              _ = 5 ^ 2 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                    (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 * (31 ^ 4 *
                      (11 ^ n.factorization 11 * 17351 ^ n.factorization 17351))))))) := by ring
              _ ≤ n := hd
          exact lt_of_lt_of_le (by norm_num [B]) hbig
        · have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 31} : Finset ℕ), q ^ n.factorization q ≤ n :=
            prod_pow_le_n (n := n) (by omega)
              (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
              (fun _ _ => le_rfl)
          simp [Finset.prod_insert, Finset.prod_singleton] at hd
          have hbig : 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 31 ^ 6 ≤ n := by
            rw [h5_2, h7_4, h2801_2] at hd
            have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
            have h2 := Nat.mul_le_mul_left (5 ^ 2 * 7 ^ 4 * 2801 ^ 2)
              (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 31) hg31_6))
            calc 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 31 ^ 6
                = 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 * ((43 ^ 4 * (37 ^ 4 * 4933)) * 31 ^ 6) := by ring
              _ ≤ 5 ^ 2 * 7 ^ 4 * 2801 ^ 2 *
                  ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                   31 ^ n.factorization 31) := h2
              _ = 5 ^ 2 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                    (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 * 31 ^ n.factorization 31))))) := by ring
              _ ≤ n := hd
          exact lt_of_lt_of_le (by norm_num [B]) hbig
      · by_cases h5_4 : n.factorization 5 = 4
        · have h11 : 11 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have h71 : 71 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
          have hp_ne71 : p ≠ 71 := by intro h; subst h; norm_num at hp12
          have ⟨he11, hg11, _⟩ := hp_spec 11 h11 hp_ne11.symm
          have hg71 : 2 ≤ n.factorization 71 := (hp_spec 71 h71 hp_ne71.symm).2.1
          have h11_2_or : n.factorization 11 = 2 ∨ 4 ≤ n.factorization 11 := by rcases he11 with ⟨k, hk⟩; omega
          rcases h11_2_or with h11_2 | hg11_4
          · have h19 : 19 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf h11 h11_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have hp_ne19 : p ≠ 19 := by intro h; subst h; norm_num at hp12
            have hg19 : 4 ≤ n.factorization 19 := ((hp_spec 19 h19 hp_ne19.symm).2.2 (by norm_num)).1
            have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 11, 71, 19} : Finset ℕ), q ^ n.factorization q ≤ n :=
              prod_pow_le_n (n := n) (by omega)
                (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
                (fun _ _ => le_rfl)
            simp [Finset.prod_insert, Finset.prod_singleton] at hd
            have hbig : 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 11 ^ 2 * 71 ^ 2 * 19 ^ 4 ≤ n := by
              rw [h5_4, h7_4, h2801_2, h11_2] at hd
              have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
              have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71)
                (Nat.pow_le_pow_right (by norm_num : 1 ≤ 19) hg19)
              have h3 := Nat.mul_le_mul_left (5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 11 ^ 2) (Nat.mul_le_mul h1 h2)
              calc 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 11 ^ 2 * 71 ^ 2 * 19 ^ 4
                  = 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 11 ^ 2 * ((43 ^ 4 * (37 ^ 4 * 4933)) * (71 ^ 2 * 19 ^ 4)) := by ring
                _ ≤ 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 11 ^ 2 *
                    ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                     (71 ^ n.factorization 71 * 19 ^ n.factorization 19)) := h3
                _ = 5 ^ 4 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                      (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 * (11 ^ 2 *
                        (71 ^ n.factorization 71 * 19 ^ n.factorization 19))))))) := by ring
                _ ≤ n := hd
            exact lt_of_lt_of_le (by norm_num [B]) hbig
          · have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 11, 71} : Finset ℕ), q ^ n.factorization q ≤ n :=
              prod_pow_le_n (n := n) (by omega)
                (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
                (fun _ _ => le_rfl)
            simp [Finset.prod_insert, Finset.prod_singleton] at hd
            have hbig : 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 11 ^ 4 * 71 ^ 2 ≤ n := by
              rw [h5_4, h7_4, h2801_2] at hd
              have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
              have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) hg11_4)
                (Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71)
              have h3 := Nat.mul_le_mul_left (5 ^ 4 * 7 ^ 4 * 2801 ^ 2) (Nat.mul_le_mul h1 h2)
              calc 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 11 ^ 4 * 71 ^ 2
                  = 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 * ((43 ^ 4 * (37 ^ 4 * 4933)) * (11 ^ 4 * 71 ^ 2)) := by ring
                _ ≤ 5 ^ 4 * 7 ^ 4 * 2801 ^ 2 *
                    ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                     (11 ^ n.factorization 11 * 71 ^ n.factorization 71)) := h3
                _ = 5 ^ 4 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                      (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 *
                        (11 ^ n.factorization 11 * 71 ^ n.factorization 71)))))) := by ring
                _ ≤ n := hd
            exact lt_of_lt_of_le (by norm_num [B]) hbig
        · by_cases h5_6 : n.factorization 5 = 6
          · have h19531 : 19531 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf hm5 h5_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have hp_ne19531 : p ≠ 19531 := by intro h; subst h; norm_num at hp12
            have hg19531 : 4 ≤ n.factorization 19531 := ((hp_spec 19531 h19531 hp_ne19531.symm).2.2 (by norm_num)).1
            have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 19531} : Finset ℕ), q ^ n.factorization q ≤ n :=
              prod_pow_le_n (n := n) (by omega)
                (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
                (fun _ _ => le_rfl)
            simp [Finset.prod_insert, Finset.prod_singleton] at hd
            have hbig : 5 ^ 6 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 19531 ^ 4 ≤ n := by
              rw [h5_6, h7_4, h2801_2] at hd
              have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
              have h2 := Nat.mul_le_mul_left (5 ^ 6 * 7 ^ 4 * 2801 ^ 2)
                (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num : 1 ≤ 19531) hg19531))
              calc 5 ^ 6 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 19531 ^ 4
                  = 5 ^ 6 * 7 ^ 4 * 2801 ^ 2 * ((43 ^ 4 * (37 ^ 4 * 4933)) * 19531 ^ 4) := by ring
                _ ≤ 5 ^ 6 * 7 ^ 4 * 2801 ^ 2 *
                    ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                     19531 ^ n.factorization 19531) := h2
                _ = 5 ^ 6 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                      (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 * 19531 ^ n.factorization 19531))))) := by ring
                _ ≤ n := hd
            exact lt_of_lt_of_le (by norm_num [B]) hbig
          · by_cases h5_8 : n.factorization 5 = 8
            · have h19 : 19 ∈ n.primeFactors :=
                prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
              have h31 : 31 ∈ n.primeFactors :=
                prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
              have hp_ne19 : p ≠ 19 := by intro h; subst h; norm_num at hp12
              have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
              have hg19 : 4 ≤ n.factorization 19 := ((hp_spec 19 h19 hp_ne19.symm).2.2 (by norm_num)).1
              have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
              have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933, 19, 31} : Finset ℕ), q ^ n.factorization q ≤ n :=
                prod_pow_le_n (n := n) (by omega)
                  (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
                  (fun _ _ => le_rfl)
              simp [Finset.prod_insert, Finset.prod_singleton] at hd
              have hbig : 5 ^ 8 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 19 ^ 4 * 31 ^ 4 ≤ n := by
                rw [h5_8, h7_4, h2801_2] at hd
                have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
                have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 19) hg19)
                  (Nat.pow_le_pow_right (by norm_num : 1 ≤ 31) hg31)
                have h3 := Nat.mul_le_mul_left (5 ^ 8 * 7 ^ 4 * 2801 ^ 2) (Nat.mul_le_mul h1 h2)
                calc 5 ^ 8 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) * 19 ^ 4 * 31 ^ 4
                    = 5 ^ 8 * 7 ^ 4 * 2801 ^ 2 * ((43 ^ 4 * (37 ^ 4 * 4933)) * (19 ^ 4 * 31 ^ 4)) := by ring
                  _ ≤ 5 ^ 8 * 7 ^ 4 * 2801 ^ 2 *
                      ((43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)) *
                       (19 ^ n.factorization 19 * 31 ^ n.factorization 31)) := h3
                  _ = 5 ^ 8 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                        (37 ^ n.factorization 37 * (4933 ^ n.factorization 4933 *
                          (19 ^ n.factorization 19 * 31 ^ n.factorization 31)))))) := by ring
                  _ ≤ n := hd
              exact lt_of_lt_of_le (by norm_num [B]) hbig
            · by_cases h5_10 : n.factorization 5 = 10
              · have h12207031 : 12207031 ∈ n.primeFactors :=
                  prime_mem_of_dvd_pp hn hperf hm5 h5_10 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
                have hp_ne : p ≠ 12207031 := by intro h; subst h; norm_num at hp12
                have hg : 4 ≤ n.factorization 12207031 := ((hp_spec 12207031 h12207031 hp_ne.symm).2.2 (by norm_num)).1
                have hle := prod_pow_le_n (n := n) (by omega) (S := ({5, 7, 12207031} : Finset ℕ))
                  (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption)
                  (f := fun q => if q = 5 then 10 else 4)
                  (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> simp <;> omega)
                simp [Finset.prod_insert, Finset.prod_singleton] at hle
                exact lt_of_lt_of_le (by norm_num [B]) hle
              · by_cases h5_12 : n.factorization 5 = 12
                · have hs512 : 305175781 ∣ n := by
                    have hd_s : (305175781 : ℕ) ∣ σ 1 (5 ^ 12) := by
                      rw [sigma_pp_eq (by norm_num)]
                      have hg := geom_sum_mul_nat 5 13 (by norm_num)
                      have hs_eq : ∑ i ∈ range 13, 5 ^ i = 305175781 := by omega
                      rw [hs_eq]
                    exact hd_s.trans (h5_12 ▸ sigma_pp_dvd_n_of_even_exp hn hperf hodd hm5 he5)
                  have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933} : Finset ℕ), q ^ n.factorization q ∣ n := by
                    have hsub_s : ({5, 7, 2801, 43, 37, 4933} : Finset ℕ) ⊆ n.primeFactors := by
                      intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                    have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
                    rwa [prime_factorization_eq (by omega)] at hdd
                  have hsub := hd
                  simp [Finset.prod_insert, Finset.prod_singleton] at hsub
                  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hn
                  by_cases h37p : p = 37
                  · have hg4933 : 4 ≤ n.factorization 4933 := ((hp_spec 4933 h4933 (by omega)).2.2 (by norm_num)).1
                    have hg37 : 1 ≤ n.factorization 37 := factorization_pos_of_mem (by omega) h37
                    have hmul : 5 ^ 12 * (7 ^ 4 * (2801 ^ 2 * (43 ^ 4 * (37 ^ 1 * 4933 ^ 4)))) ∣
                        5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (2801 ^ n.factorization 2801 *
                          (43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)))) :=
                      Nat.mul_dvd_mul (h5_12 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_4 ▸ dvd_rfl)
                        (Nat.mul_dvd_mul (h2801_2 ▸ dvd_rfl) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 43 hg43)
                          (Nat.mul_dvd_mul (Nat.pow_dvd_pow 37 hg37) (Nat.pow_dvd_pow 4933 hg4933)))))
                    have hd_eq : 5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 * 4933 ^ 4 =
                        5 ^ 12 * (7 ^ 4 * (2801 ^ 2 * (43 ^ 4 * (37 ^ 1 * 4933 ^ 4)))) := by ring
                    have hd_sub : 5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 * 4933 ^ 4 ∣ n := hd_eq ▸ hmul.trans hsub
                    have hcop : (305175781 : ℕ).Coprime (5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 * 4933 ^ 4) := by norm_num
                    have hmd : 305175781 * (5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 * 4933 ^ 4) ∣ n :=
                      hcop.mul_dvd_of_dvd_of_dvd hs512 hd_sub
                    exact lt_of_lt_of_le (by norm_num [B]) (Nat.le_of_dvd hn_pos hmd)
                  · have hg37 : 4 ≤ n.factorization 37 := ((hp_spec 37 h37 (Ne.symm h37p)).2.2 (by norm_num)).1
                    have hg4933 : 1 ≤ n.factorization 4933 := factorization_pos_of_mem (by omega) h4933
                    have hmul : 5 ^ 12 * (7 ^ 4 * (2801 ^ 2 * (43 ^ 4 * (37 ^ 4 * 4933 ^ 1)))) ∣
                        5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (2801 ^ n.factorization 2801 *
                          (43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)))) :=
                      Nat.mul_dvd_mul (h5_12 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_4 ▸ dvd_rfl)
                        (Nat.mul_dvd_mul (h2801_2 ▸ dvd_rfl) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 43 hg43)
                          (Nat.mul_dvd_mul (Nat.pow_dvd_pow 37 hg37) (Nat.pow_dvd_pow 4933 hg4933)))))
                    have hd_eq : 5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 ^ 4 * 4933 =
                        5 ^ 12 * (7 ^ 4 * (2801 ^ 2 * (43 ^ 4 * (37 ^ 4 * 4933 ^ 1)))) := by ring
                    have hd_sub : 5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 ^ 4 * 4933 ∣ n := hd_eq ▸ hmul.trans hsub
                    have hcop : (305175781 : ℕ).Coprime (5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 ^ 4 * 4933) := by norm_num
                    have hmd : 305175781 * (5 ^ 12 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * 37 ^ 4 * 4933) ∣ n :=
                      hcop.mul_dvd_of_dvd_of_dvd hs512 hd_sub
                    exact lt_of_lt_of_le (by norm_num [B]) (Nat.le_of_dvd hn_pos hmd)
                · have hg5_14 : 14 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
                  have hd : ∏ q ∈ ({5, 7, 2801, 43, 37, 4933} : Finset ℕ), q ^ n.factorization q ≤ n :=
                    prod_pow_le_n (n := n) (by omega)
                      (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
                      (fun _ _ => le_rfl)
                  simp [Finset.prod_insert, Finset.prod_singleton] at hd
                  have hbig : 5 ^ 14 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933) ≤ n := by
                    rw [h7_4, h2801_2] at hd
                    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 43) hg43) h37_4933
                    have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hg5_14)
                      (Nat.mul_le_mul_left (7 ^ 4 * 2801 ^ 2) h1)
                    calc 5 ^ 14 * 7 ^ 4 * 2801 ^ 2 * 43 ^ 4 * (37 ^ 4 * 4933)
                        = 5 ^ 14 * (7 ^ 4 * 2801 ^ 2 * (43 ^ 4 * (37 ^ 4 * 4933))) := by ring
                      _ ≤ 5 ^ n.factorization 5 * (7 ^ 4 * 2801 ^ 2 *
                            (43 ^ n.factorization 43 * (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933))) := h2
                      _ = 5 ^ n.factorization 5 * (7 ^ 4 * (2801 ^ 2 * (43 ^ n.factorization 43 *
                            (37 ^ n.factorization 37 * 4933 ^ n.factorization 4933)))) := by ring
                      _ ≤ n := hd
                  exact lt_of_lt_of_le (by norm_num [B]) hbig
    · by_cases h2801_4 : n.factorization 2801 = 4
      · have h6294091 : 6294091 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf h2801 h2801_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne6294091 : p ≠ 6294091 := by intro h; subst h; norm_num at hp12
        have hg6294091 : 4 ≤ n.factorization 6294091 := ((hp_spec 6294091 h6294091 hp_ne6294091.symm).2.2 (by norm_num)).1
        have hle := prod_pow_le_n (n := n) (by omega)
          (S := ({2801, 6294091} : Finset ℕ))
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
          (f := fun _ => 4)
          (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> [omega; exact hg6294091])
        have : 2801 ^ 4 * 6294091 ^ 4 ≤ n := by
          rw [Finset.prod_pair (by norm_num)] at hle; simpa using hle
        exact lt_of_lt_of_le (by norm_num [B]) this
      · have hg2801_6 : 6 ≤ n.factorization 2801 := by rcases he2801 with ⟨k, hk⟩; omega
        exact gt_B_of_pow_ge hn hperf hodd h2801 he2801
          ((by norm_num : 1274753452762286300 ≤ 2801 ^ 6).trans (Nat.pow_le_pow_right (by norm_num) hg2801_6))
  · -- Branch B: e_7 = 6 → 29, 4733 ∈ n.primeFactors
    have h29 : 29 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have h4733 : 4733 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne29 : p ≠ 29 := by intro h; subst h; norm_num at hp12
    have hp_ne4733 : p ≠ 4733 := by intro h; subst h; norm_num at hp12
    have hg29 : 2 ≤ n.factorization 29 := (hp_spec 29 h29 hp_ne29.symm).2.1
    have ⟨he4733, hg4733, _⟩ := hp_spec 4733 h4733 hp_ne4733.symm
    by_cases h4733_2 : n.factorization 4733 = 2
    · -- σ(4733^2) = 22406023 (prime, ≡ 7 mod 12) → 22406023^4 * 4733^2 * 7^6 > B!
      have h22406023 : 22406023 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf h4733 h4733_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne22406023 : p ≠ 22406023 := by intro h; subst h; norm_num at hp12
      have hg22406023 : 4 ≤ n.factorization 22406023 := ((hp_spec 22406023 h22406023 hp_ne22406023.symm).2.2 (by norm_num)).1
      have hle := prod_pow_le_n (n := n) (by omega)
        (S := ({7, 4733, 22406023} : Finset ℕ))
        (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption)
        (f := fun q => if q = 7 then 6 else if q = 4733 then 2 else 4)
        (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> simp <;> omega)
      simp [Finset.prod_insert, Finset.prod_singleton] at hle
      exact lt_of_lt_of_le (by norm_num [B]) hle
    · by_cases h4733_4 : n.factorization 4733 = 4
      · -- Split e_5 = 2, 4, 6, 8, ≥ 10
        by_cases h5_2 : n.factorization 5 = 2
        · have h31 : 31 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
          have ⟨he31, _, hm31⟩ := hp_spec 31 h31 hp_ne31.symm
          have hg31 : 4 ≤ n.factorization 31 := (hm31 (by norm_num)).1
          have h31_4_or : n.factorization 31 = 4 ∨ 6 ≤ n.factorization 31 := by rcases he31 with ⟨k, hk⟩; omega
          rcases h31_4_or with h31_4 | hg31_6
          · have h11 : 11 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have h17351 : 17351 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf h31 h31_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
            have hp_ne17351 : p ≠ 17351 := by intro h; subst h; norm_num at hp12
            have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 hp_ne11.symm).2.1
            have hg17351 : 2 ≤ n.factorization 17351 := (hp_spec 17351 h17351 hp_ne17351.symm).2.1
            have hd := prod_pow_le_n (n := n) (by omega)
              (S := ({5, 7, 29, 4733, 31, 11, 17351} : Finset ℕ))
              (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
              (f := fun q => if q = 5 then 2 else if q = 7 then 6 else if q = 29 then 2
                else if q = 4733 then 4 else if q = 31 then 4 else 2)
              (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega)
            simp [Finset.prod_insert, Finset.prod_singleton] at hd
            exact lt_of_lt_of_le (by norm_num [B]) hd
          · set S₀ : Finset ℕ := {5, 7, 29, 4733, 31}
            refine close_with7_via_191 hn hperf hodd h3 hp hp12 hp_spec (S₀ := S₀)
              (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
              (by simp [S₀, hp_ne5, hp_ne7, hp_ne29, hp_ne4733, hp_ne31])
              (by simp [S₀]) (by simp [S₀])
              (base₀ := (5 ^ 2 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 31 ^ 6 : ℝ)) ?_ (by positivity)
              (rat₀ := (781 / 500 : ℝ)) ?_ (by positivity) ?_
            · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
              exact_mod_cast (show 5 ^ 2 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 31 ^ 6 ≤
                5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (29 ^ n.factorization 29 *
                  (4733 ^ n.factorization 4733 * 31 ^ n.factorization 31))) by
                  rw [h5_2, h7_6, h4733_4]
                  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 29) hg29)
                    (Nat.mul_le_mul_left (4733 ^ 4) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 31) hg31_6))
                  have h2 := Nat.mul_le_mul_left (5 ^ 2 * 7 ^ 6) h1
                  calc 5 ^ 2 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 31 ^ 6
                      = 5 ^ 2 * 7 ^ 6 * (29 ^ 2 * (4733 ^ 4 * 31 ^ 6)) := by ring
                    _ ≤ 5 ^ 2 * 7 ^ 6 * (29 ^ n.factorization 29 * (4733 ^ 4 * 31 ^ n.factorization 31)) := h2
                    _ = 5 ^ 2 * (7 ^ 6 * (29 ^ n.factorization 29 * (4733 ^ 4 * 31 ^ n.factorization 31))) := by ring)
            · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
            · intro b11 b17 b23 _ _ _
              cases b11 <;> cases b17 <;> cases b23 <;> refine ⟨by norm_num [B], by norm_num [B], by norm_num [B]⟩
        · by_cases h5_4 : n.factorization 5 = 4
          · have h11 : 11 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have h71 : 71 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
            have hp_ne71 : p ≠ 71 := by intro h; subst h; norm_num at hp12
            have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 hp_ne11.symm).2.1
            have hg71 : 2 ≤ n.factorization 71 := (hp_spec 71 h71 hp_ne71.symm).2.1
            set S₀ : Finset ℕ := {5, 7, 29, 4733, 11, 71}
            refine close_with7_via_191 hn hperf hodd h3 hp hp12 hp_spec (S₀ := S₀)
              (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
              (by simp [S₀, hp_ne5, hp_ne7, hp_ne29, hp_ne4733, hp_ne11, hp_ne71])
              (by simp [S₀]) (by simp [S₀])
              (base₀ := (5 ^ 4 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 11 ^ 2 * 71 ^ 2 : ℝ)) ?_ (by positivity)
              (rat₀ := (843 / 500 : ℝ)) ?_ (by positivity) ?_
            · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
              exact_mod_cast (show 5 ^ 4 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 11 ^ 2 * 71 ^ 2 ≤
                5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (29 ^ n.factorization 29 *
                  (4733 ^ n.factorization 4733 * (11 ^ n.factorization 11 * 71 ^ n.factorization 71)))) by
                  rw [h5_4, h7_6, h4733_4]
                  have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) hg11)
                    (Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71)
                  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 29) hg29)
                    (Nat.mul_le_mul_left (4733 ^ 4) h1)
                  have h3 := Nat.mul_le_mul_left (5 ^ 4 * 7 ^ 6) h2
                  calc 5 ^ 4 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 * 11 ^ 2 * 71 ^ 2
                      = 5 ^ 4 * 7 ^ 6 * (29 ^ 2 * (4733 ^ 4 * (11 ^ 2 * 71 ^ 2))) := by ring
                    _ ≤ 5 ^ 4 * 7 ^ 6 * (29 ^ n.factorization 29 * (4733 ^ 4 * (11 ^ n.factorization 11 * 71 ^ n.factorization 71))) := h3
                    _ = 5 ^ 4 * (7 ^ 6 * (29 ^ n.factorization 29 * (4733 ^ 4 * (11 ^ n.factorization 11 * 71 ^ n.factorization 71)))) := by ring)
            · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
            · intro b11 b17 b23 hnb11 _ _
              cases b11
              · cases b17 <;> cases b23 <;> refine ⟨by norm_num [B], by norm_num [B], by norm_num [B]⟩
              · exact (hnb11 rfl (by simp [S₀])).elim
          · by_cases h5_6 : n.factorization 5 = 6
            · have h19531 : 19531 ∈ n.primeFactors :=
                prime_mem_of_dvd_pp hn hperf hm5 h5_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
              have hp_ne19531 : p ≠ 19531 := by intro h; subst h; norm_num at hp12
              have hg19531 : 4 ≤ n.factorization 19531 := ((hp_spec 19531 h19531 hp_ne19531.symm).2.2 (by norm_num)).1
              have hle := prod_pow_le_n (n := n) (by omega)
                (S := ({5, 7, 4733, 19531} : Finset ℕ))
                (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
                (f := fun q => if q = 5 then 6 else if q = 7 then 6 else if q = 4733 then 4 else 4)
                (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl|rfl <;> simp <;> omega)
              simp [Finset.prod_insert, Finset.prod_singleton] at hle
              exact lt_of_lt_of_le (by norm_num [B]) hle
            · have hg5_8 : 8 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
              set S₀ : Finset ℕ := {5, 7, 29, 4733}
              refine close_with7_via_191 hn hperf hodd h3 hp hp12 hp_spec (S₀ := S₀)
                (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
                (by simp [S₀, hp_ne5, hp_ne7, hp_ne29, hp_ne4733])
                (by simp [S₀]) (by simp [S₀])
                (base₀ := (5 ^ 8 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 : ℝ)) ?_ (by positivity)
                (rat₀ := (1511 / 1000 : ℝ)) ?_ (by positivity) ?_
              · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
                exact_mod_cast (show 5 ^ 8 * 7 ^ 6 * 29 ^ 2 * 4733 ^ 4 ≤
                  5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (29 ^ n.factorization 29 * 4733 ^ n.factorization 4733)) by
                  rw [h7_6, h4733_4]
                  nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hg5_8,
                    Nat.pow_le_pow_right (by norm_num : 1 ≤ 29) hg29])
              · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
              · intro b11 b17 b23 _ _ _
                cases b11 <;> cases b17 <;> cases b23 <;> refine ⟨by norm_num [B], by norm_num [B], by norm_num [B]⟩
      · have hg4733_6 : 6 ≤ n.factorization 4733 := by rcases he4733 with ⟨k, hk⟩; omega
        exact gt_B_of_pow_ge hn hperf hodd h4733 he4733
          ((by norm_num : 1274753452762286300 ≤ 4733 ^ 6).trans (Nat.pow_le_pow_right (by norm_num) hg4733_6))
  · -- Branch C: e_7 = 10 → 1123, 293459 ∈ n.primeFactors
    have h1123 : 1123 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_10 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have h293459 : 293459 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_10 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne1123 : p ≠ 1123 := by intro h; subst h; norm_num at hp12
    have hp_ne293459 : p ≠ 293459 := by intro h; subst h; norm_num at hp12
    have hg1123 : 4 ≤ n.factorization 1123 := ((hp_spec 1123 h1123 hp_ne1123.symm).2.2 (by norm_num)).1
    have hg293459 : 2 ≤ n.factorization 293459 := (hp_spec 293459 h293459 hp_ne293459.symm).2.1
    set S₀ : Finset ℕ := {5, 7, 1123, 293459}
    refine close_with7_via_191 hn hperf hodd h3 hp hp12 hp_spec (S₀ := S₀)
      (by intro x hx; simp [S₀] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
      (by simp [S₀, hp_ne5, hp_ne7, hp_ne1123, hp_ne293459])
      (by simp [S₀]) (by simp [S₀])
      (base₀ := (5 ^ 2 * 7 ^ 10 * 1123 ^ 4 * 293459 ^ 2 : ℝ)) ?_ (by positivity)
      (rat₀ := (73 / 50 : ℝ)) ?_ (by positivity) ?_
    · simp [S₀, Finset.prod_insert, Finset.prod_singleton]
      exact_mod_cast (show 5 ^ 2 * 7 ^ 10 * 1123 ^ 4 * 293459 ^ 2 ≤
        5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (1123 ^ n.factorization 1123 * 293459 ^ n.factorization 293459)) by
        rw [h7_10]
        have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 1123) hg1123)
          (Nat.pow_le_pow_right (by norm_num : 1 ≤ 293459) hg293459)
        have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hg5)
          (Nat.mul_le_mul_left (7 ^ 10) h1)
        calc 5 ^ 2 * 7 ^ 10 * 1123 ^ 4 * 293459 ^ 2
            = 5 ^ 2 * (7 ^ 10 * (1123 ^ 4 * 293459 ^ 2)) := by ring
          _ ≤ 5 ^ n.factorization 5 * (7 ^ 10 * (1123 ^ n.factorization 1123 * 293459 ^ n.factorization 293459)) := h2)
    · simp [S₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
    · intro b11 b17 b23 _ _ _
      cases b11 <;> cases b17 <;> cases b23 <;> refine ⟨by norm_num [B], by norm_num [B], by norm_num [B]⟩
  · -- Branch D: e_7 = 12 → 16148168401 ∣ n
    have h16 : 16148168401 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_12 prime_16148168401 (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    -- If p = 16148168401, e_16 ≥ 1, else e_16 ≥ 4!
    by_cases h5_2 : n.factorization 5 = 2
    · have h31 : 31 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
      have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
      by_cases hp16 : p = 16148168401
      · set U₀ : Finset ℕ := {5, 7, 31, 16148168401}
        refine close_with7_sp_in hn hperf hodd h3 hp_spec (U₀ := U₀)
          (by intro x hx; simp [U₀] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
          (by simp [U₀, hp16]) (by simp [U₀]) (by simp [U₀]) (by omega)
          (base₀ := (5 ^ 2 * 7 ^ 12 * 31 ^ 4 * 16148168401 : ℝ)) ?_ (by positivity)
          (rat₀ := (1507 / 1000 : ℝ)) ?_ (by positivity) ?_
        · simp [U₀, Finset.prod_insert, Finset.prod_singleton]
          exact_mod_cast (show 5 ^ 2 * 7 ^ 12 * 31 ^ 4 * 16148168401 ≤
            5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (31 ^ n.factorization 31 * 16148168401 ^ n.factorization 16148168401)) by
            rw [h5_2, h7_12]
            have h16e : 1 ≤ n.factorization 16148168401 := factorization_pos_of_mem (by omega) h16
            nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 31) hg31,
              Nat.pow_le_pow_right (by norm_num : 1 ≤ 16148168401) h16e])
        · simp [U₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
        · intro b11 b13 b17 b23 _ _ _ _
          cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> norm_num [B]
      · have hg16 : 4 ≤ n.factorization 16148168401 := ((hp_spec 16148168401 h16 (Ne.symm hp16)).2.2 (by norm_num)).1
        have hle := prod_pow_le_n (n := n) (by omega) (S := ({16148168401} : Finset ℕ)) (by simp [h16])
          (f := fun _ => 4) (by simp [hg16])
        simp at hle
        exact lt_of_lt_of_le (by norm_num [B]) hle
    · by_cases h5_4 : n.factorization 5 = 4
      · have h11 : 11 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have h71 : 71 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        by_cases hp16 : p = 16148168401
        · have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 (by omega)).2.1
          have hg71 : 2 ≤ n.factorization 71 := (hp_spec 71 h71 (by omega)).2.1
          set U₀ : Finset ℕ := {5, 7, 11, 71, 16148168401}
          refine close_with7_sp_in hn hperf hodd h3 hp_spec (U₀ := U₀)
            (by intro x hx; simp [U₀] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
            (by simp [U₀, hp16]) (by simp [U₀]) (by simp [U₀]) (by omega)
            (base₀ := (5 ^ 4 * 7 ^ 12 * 11 ^ 2 * 71 ^ 2 * 16148168401 : ℝ)) ?_ (by positivity)
            (rat₀ := (407 / 250 : ℝ)) ?_ (by positivity) ?_
          · simp [U₀, Finset.prod_insert, Finset.prod_singleton]
            exact_mod_cast (show 5 ^ 4 * 7 ^ 12 * 11 ^ 2 * 71 ^ 2 * 16148168401 ≤
              5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (11 ^ n.factorization 11 *
                (71 ^ n.factorization 71 * 16148168401 ^ n.factorization 16148168401))) by
              rw [h5_4, h7_12]
              have h16e : 1 ≤ n.factorization 16148168401 := factorization_pos_of_mem (by omega) h16
              have h1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 71) hg71)
                (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 16148168401) h16e)
              have h2 := Nat.mul_le_mul_left (5 ^ 4 * 7 ^ 12)
                (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 1 ≤ 11) hg11) h1)
              calc 5 ^ 4 * 7 ^ 12 * 11 ^ 2 * 71 ^ 2 * 16148168401
                  = 5 ^ 4 * 7 ^ 12 * (11 ^ 2 * (71 ^ 2 * 16148168401)) := by ring
                _ ≤ 5 ^ 4 * 7 ^ 12 * (11 ^ n.factorization 11 *
                      (71 ^ n.factorization 71 * 16148168401 ^ n.factorization 16148168401)) := h2
                _ = 5 ^ 4 * (7 ^ 12 * (11 ^ n.factorization 11 *
                      (71 ^ n.factorization 71 * 16148168401 ^ n.factorization 16148168401))) := by ring)
          · simp [U₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
          · intro b11 b13 b17 b23 hnb11 _ _ _
            cases b11
            · cases b13 <;> cases b17 <;> cases b23 <;> norm_num [B]
            · exact (hnb11 rfl (by simp [U₀])).elim
        · have hg16 : 4 ≤ n.factorization 16148168401 := ((hp_spec 16148168401 h16 (Ne.symm hp16)).2.2 (by norm_num)).1
          have hle := prod_pow_le_n (n := n) (by omega) (S := ({16148168401} : Finset ℕ)) (by simp [h16])
            (f := fun _ => 4) (by simp [hg16])
          simp at hle
          exact lt_of_lt_of_le (by norm_num [B]) hle
      · by_cases h5_6 : n.factorization 5 = 6
        · have h19531 : 19531 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne19531 : p ≠ 19531 := by intro h; subst h; norm_num at hp12
          have hg19531 : 4 ≤ n.factorization 19531 := ((hp_spec 19531 h19531 hp_ne19531.symm).2.2 (by norm_num)).1
          have hle := prod_pow_le_n (n := n) (by omega) (S := ({5, 7, 16148168401, 19531} : Finset ℕ))
            (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
            (f := fun q => if q = 5 then 6 else if q = 7 then 12 else if q = 16148168401 then 1 else 4)
            (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl|rfl <;> simp
                · omega
                · omega
                · exact factorization_pos_of_mem (by omega) h16
                · exact hg19531)
          simp [Finset.prod_insert, Finset.prod_singleton] at hle
          exact lt_of_lt_of_le (by norm_num [B]) hle
        · have hg5_8 : 8 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
          by_cases h5_8 : n.factorization 5 = 8
          · have h19 : 19 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have h31 : 31 ∈ n.primeFactors :=
              prime_mem_of_dvd_pp hn hperf hm5 h5_8 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
            have hp_ne19 : p ≠ 19 := by intro h; subst h; norm_num at hp12
            have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
            have hg19 : 4 ≤ n.factorization 19 := ((hp_spec 19 h19 hp_ne19.symm).2.2 (by norm_num)).1
            have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
            have hle := prod_pow_le_n (n := n) (by omega) (S := ({5, 7, 16148168401, 19, 31} : Finset ℕ))
              (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption)
              (f := fun q => if q = 5 then 8 else if q = 7 then 12 else if q = 16148168401 then 1 else 4)
              (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp
                  · omega
                  · omega
                  · exact factorization_pos_of_mem (by omega) h16
                  · exact hg19
                  · exact hg31)
            simp [Finset.prod_insert, Finset.prod_singleton] at hle
            exact lt_of_lt_of_le (by norm_num [B]) hle
          · by_cases h5_10 : n.factorization 5 = 10
            · have h12207031 : 12207031 ∈ n.primeFactors :=
                prime_mem_of_dvd_pp hn hperf hm5 h5_10 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
              have hp_ne : p ≠ 12207031 := by intro h; subst h; norm_num at hp12
              have hg : 4 ≤ n.factorization 12207031 := ((hp_spec 12207031 h12207031 hp_ne.symm).2.2 (by norm_num)).1
              have hle := prod_pow_le_n (n := n) (by omega) (S := ({5, 7, 12207031} : Finset ℕ))
                (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption)
                (f := fun q => if q = 5 then 10 else if q = 7 then 12 else 4)
                (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl <;> simp <;> omega)
              simp [Finset.prod_insert, Finset.prod_singleton] at hle
              exact lt_of_lt_of_le (by norm_num [B]) hle
            · have hg5_12 : 12 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
              by_cases hp16 : p = 16148168401
              · set U₀ : Finset ℕ := {5, 7, 16148168401}
                refine close_with7_sp_in hn hperf hodd h3 hp_spec (U₀ := U₀)
                  (by intro x hx; simp [U₀] at hx; rcases hx with rfl|rfl|rfl <;> assumption)
                  (by simp [U₀, hp16]) (by simp [U₀]) (by simp [U₀]) (by omega)
                  (base₀ := (5 ^ 12 * 7 ^ 12 * 16148168401 : ℝ)) ?_ (by positivity)
                  (rat₀ := (1459 / 1000 : ℝ)) ?_ (by positivity) ?_
                · simp [U₀, Finset.prod_insert, Finset.prod_singleton]
                  exact_mod_cast (show 5 ^ 12 * 7 ^ 12 * 16148168401 ≤
                    5 ^ n.factorization 5 * (7 ^ n.factorization 7 * 16148168401 ^ n.factorization 16148168401) by
                    rw [h7_12]
                    have h16e : 1 ≤ n.factorization 16148168401 := factorization_pos_of_mem (by omega) h16
                    nlinarith [Nat.pow_le_pow_right (by norm_num : 1 ≤ 5) hg5_12,
                      Nat.pow_le_pow_right (by norm_num : 1 ≤ 16148168401) h16e])
                · simp [U₀, Finset.prod_insert, Finset.prod_singleton]; norm_num
                · intro b11 b13 b17 b23 _ _ _ _
                  cases b11 <;> cases b13 <;> cases b17 <;> cases b23 <;> norm_num [B]
              · have hg16 : 4 ≤ n.factorization 16148168401 := ((hp_spec 16148168401 h16 (Ne.symm hp16)).2.2 (by norm_num)).1
                have hle := prod_pow_le_n (n := n) (by omega) (S := ({16148168401} : Finset ℕ)) (by simp [h16])
                  (f := fun _ => 4) (by simp [hg16])
                simp at hle
                exact lt_of_lt_of_le (by norm_num [B]) hle
  · -- Branch E: e_7 = 16 → σ(7^16) = 14009 * 2767631689 (pure ℕ!)
    have h14009 : 14009 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_16 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne14009 : p ≠ 14009 := by intro h; subst h; norm_num at hp12
    have hg14009 : 2 ≤ n.factorization 14009 := (hp_spec 14009 h14009 hp_ne14009.symm).2.1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
    have hc16 : 2767631689 ∣ n :=
      ((by rw [sigma_pp_eq (by norm_num)]; norm_num : (2767631689 : ℕ) ∣ σ 1 (7 ^ 16))).trans
        (h7_16 ▸ sigma_pp_dvd_n_of_even_exp hn hperf hodd hm7 he7)
    by_cases h5_2 : n.factorization 5 = 2
    · have h31 : 31 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
      have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
      have hd1 : 5 ^ 2 * 7 ^ 16 * 14009 ^ 2 * 31 ^ 4 ∣ n := by
        have hsub : ∏ q ∈ ({5, 7, 14009, 31} : Finset ℕ), q ^ n.factorization q ∣ n := by
          have hsub_s : ({5, 7, 14009, 31} : Finset ℕ) ⊆ n.primeFactors := by
            intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
          have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
          rwa [prime_factorization_eq hn0] at hdd
        simp [Finset.prod_insert, Finset.prod_singleton] at hsub
        have hmul : 5 ^ 2 * (7 ^ 16 * (14009 ^ 2 * 31 ^ 4)) ∣
            5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (14009 ^ n.factorization 14009 * 31 ^ n.factorization 31)) :=
          Nat.mul_dvd_mul (h5_2 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_16 ▸ dvd_rfl)
            (Nat.mul_dvd_mul (Nat.pow_dvd_pow 14009 hg14009) (Nat.pow_dvd_pow 31 hg31)))
        exact (by ring : 5 ^ 2 * 7 ^ 16 * 14009 ^ 2 * 31 ^ 4 =
          5 ^ 2 * (7 ^ 16 * (14009 ^ 2 * 31 ^ 4))) ▸ hmul.trans hsub
      have hcop : (2767631689 : ℕ).Coprime (5 ^ 2 * 7 ^ 16 * 14009 ^ 2 * 31 ^ 4) := by norm_num
      have hle := Nat.le_of_dvd hn_pos (hcop.mul_dvd_of_dvd_of_dvd hc16 hd1)
      exact lt_of_lt_of_le (by norm_num [B]) hle
    · by_cases h5_4 : n.factorization 5 = 4
      · have h11 : 11 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have h71 : 71 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
        have hp_ne71 : p ≠ 71 := by intro h; subst h; norm_num at hp12
        have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 hp_ne11.symm).2.1
        have hg71 : 2 ≤ n.factorization 71 := (hp_spec 71 h71 hp_ne71.symm).2.1
        have hd1 : 5 ^ 4 * 7 ^ 16 * 14009 ^ 2 * 11 ^ 2 * 71 ^ 2 ∣ n := by
          have hsub : ∏ q ∈ ({5, 7, 14009, 11, 71} : Finset ℕ), q ^ n.factorization q ∣ n := by
            have hsub_s : ({5, 7, 14009, 11, 71} : Finset ℕ) ⊆ n.primeFactors := by
              intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
            have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
            rwa [prime_factorization_eq hn0] at hdd
          simp [Finset.prod_insert, Finset.prod_singleton] at hsub
          have hmul : 5 ^ 4 * (7 ^ 16 * (14009 ^ 2 * (11 ^ 2 * 71 ^ 2))) ∣
              5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (14009 ^ n.factorization 14009 * (11 ^ n.factorization 11 * 71 ^ n.factorization 71))) :=
            Nat.mul_dvd_mul (h5_4 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_16 ▸ dvd_rfl)
              (Nat.mul_dvd_mul (Nat.pow_dvd_pow 14009 hg14009) (Nat.mul_dvd_mul (Nat.pow_dvd_pow 11 hg11) (Nat.pow_dvd_pow 71 hg71))))
          exact (by ring : 5 ^ 4 * 7 ^ 16 * 14009 ^ 2 * 11 ^ 2 * 71 ^ 2 =
            5 ^ 4 * (7 ^ 16 * (14009 ^ 2 * (11 ^ 2 * 71 ^ 2)))) ▸ hmul.trans hsub
        have hcop : (2767631689 : ℕ).Coprime (5 ^ 4 * 7 ^ 16 * 14009 ^ 2 * 11 ^ 2 * 71 ^ 2) := by norm_num
        have hle := Nat.le_of_dvd hn_pos (hcop.mul_dvd_of_dvd_of_dvd hc16 hd1)
        exact lt_of_lt_of_le (by norm_num [B]) hle
      · by_cases h5_6 : n.factorization 5 = 6
        · have h19531 : 19531 ∈ n.primeFactors :=
            prime_mem_of_dvd_pp hn hperf hm5 h5_6 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
          have hp_ne19531 : p ≠ 19531 := by intro h; subst h; norm_num at hp12
          have hg19531 : 4 ≤ n.factorization 19531 := ((hp_spec 19531 h19531 hp_ne19531.symm).2.2 (by norm_num)).1
          have hle := prod_pow_le_n (n := n) (by omega) (S := ({5, 7, 14009, 19531} : Finset ℕ))
            (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
            (f := fun q => if q = 5 then 6 else if q = 7 then 16 else if q = 14009 then 2 else 4)
            (by intro q hq; simp at hq; rcases hq with rfl|rfl|rfl|rfl <;> simp <;> omega)
          simp [Finset.prod_insert, Finset.prod_singleton] at hle
          exact lt_of_lt_of_le (by norm_num [B]) hle
        · have hg5_8 : 8 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
          have hd1 : 5 ^ 8 * 7 ^ 16 * 14009 ^ 2 ∣ n := by
            have hsub : ∏ q ∈ ({5, 7, 14009} : Finset ℕ), q ^ n.factorization q ∣ n := by
              have hsub_s : ({5, 7, 14009} : Finset ℕ) ⊆ n.primeFactors := by
                intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
              have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
              rwa [prime_factorization_eq hn0] at hdd
            simp [Finset.prod_insert, Finset.prod_singleton] at hsub
            have hmul : 5 ^ 8 * (7 ^ 16 * 14009 ^ 2) ∣
                5 ^ n.factorization 5 * (7 ^ n.factorization 7 * 14009 ^ n.factorization 14009) :=
              Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 hg5_8) (Nat.mul_dvd_mul (h7_16 ▸ dvd_rfl) (Nat.pow_dvd_pow 14009 hg14009))
            exact (by ring : 5 ^ 8 * 7 ^ 16 * 14009 ^ 2 =
              5 ^ 8 * (7 ^ 16 * 14009 ^ 2)) ▸ hmul.trans hsub
          have hcop : (2767631689 : ℕ).Coprime (5 ^ 8 * 7 ^ 16 * 14009 ^ 2) := by norm_num
          have hle := Nat.le_of_dvd hn_pos (hcop.mul_dvd_of_dvd_of_dvd hc16 hd1)
          exact lt_of_lt_of_le (by norm_num [B]) hle
  · -- Branch F: e_7 = 18 → σ(7^18) = 419 * 4534166740403 (pure ℕ!)
    have h419 : 419 ∈ n.primeFactors :=
      prime_mem_of_dvd_pp hn hperf hm7 h7_18 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
    have hp_ne419 : p ≠ 419 := by intro h; subst h; norm_num at hp12
    have hg419 : 2 ≤ n.factorization 419 := (hp_spec 419 h419 hp_ne419.symm).2.1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le (by norm_num) hn
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
    have hc18 : 4534166740403 ∣ n :=
      ((by rw [sigma_pp_eq (by norm_num)]; norm_num : (4534166740403 : ℕ) ∣ σ 1 (7 ^ 18))).trans
        (h7_18 ▸ sigma_pp_dvd_n_of_even_exp hn hperf hodd hm7 he7)
    by_cases h5_2 : n.factorization 5 = 2
    · have h31 : 31 ∈ n.primeFactors :=
        prime_mem_of_dvd_pp hn hperf hm5 h5_2 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
      have hp_ne31 : p ≠ 31 := by intro h; subst h; norm_num at hp12
      have hg31 : 4 ≤ n.factorization 31 := ((hp_spec 31 h31 hp_ne31.symm).2.2 (by norm_num)).1
      have hd1 : 5 ^ 2 * 7 ^ 18 * 419 ^ 2 * 31 ^ 4 ∣ n := by
        have hsub : ∏ q ∈ ({5, 7, 419, 31} : Finset ℕ), q ^ n.factorization q ∣ n := by
          have hsub_s : ({5, 7, 419, 31} : Finset ℕ) ⊆ n.primeFactors := by
            intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
          have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
          rwa [prime_factorization_eq (by omega)] at hdd
        simp [Finset.prod_insert, Finset.prod_singleton] at hsub
        have hmul : 5 ^ 2 * (7 ^ 18 * (419 ^ 2 * 31 ^ 4)) ∣
            5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (419 ^ n.factorization 419 * 31 ^ n.factorization 31)) :=
          Nat.mul_dvd_mul (h5_2 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_18 ▸ dvd_rfl)
            (Nat.mul_dvd_mul (Nat.pow_dvd_pow 419 hg419) (Nat.pow_dvd_pow 31 hg31)))
        exact (by ring : 5 ^ 2 * 7 ^ 18 * 419 ^ 2 * 31 ^ 4 =
          5 ^ 2 * (7 ^ 18 * (419 ^ 2 * 31 ^ 4))) ▸ hmul.trans hsub
      have hcop : (4534166740403 : ℕ).Coprime (5 ^ 2 * 7 ^ 18 * 419 ^ 2 * 31 ^ 4) := by norm_num
      have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hc18 hd1)
      exact lt_of_lt_of_le (by norm_num [B]) hle
    · by_cases h5_4 : n.factorization 5 = 4
      · have h11 : 11 ∈ n.primeFactors :=
          prime_mem_of_dvd_pp hn hperf hm5 h5_4 (by norm_num) (by norm_num) (by rw [sigma_pp_eq (by norm_num)]; norm_num)
        have hp_ne11 : p ≠ 11 := by intro h; subst h; norm_num at hp12
        have hg11 : 2 ≤ n.factorization 11 := (hp_spec 11 h11 hp_ne11.symm).2.1
        have hd1 : 5 ^ 4 * 7 ^ 18 * 419 ^ 2 * 11 ^ 2 ∣ n := by
          have hsub : ∏ q ∈ ({5, 7, 419, 11} : Finset ℕ), q ^ n.factorization q ∣ n := by
            have hsub_s : ({5, 7, 419, 11} : Finset ℕ) ⊆ n.primeFactors := by
              intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption
            have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
            rwa [prime_factorization_eq (by omega)] at hdd
          simp [Finset.prod_insert, Finset.prod_singleton] at hsub
          have hmul : 5 ^ 4 * (7 ^ 18 * (419 ^ 2 * 11 ^ 2)) ∣
              5 ^ n.factorization 5 * (7 ^ n.factorization 7 * (419 ^ n.factorization 419 * 11 ^ n.factorization 11)) :=
            Nat.mul_dvd_mul (h5_4 ▸ dvd_rfl) (Nat.mul_dvd_mul (h7_18 ▸ dvd_rfl)
              (Nat.mul_dvd_mul (Nat.pow_dvd_pow 419 hg419) (Nat.pow_dvd_pow 11 hg11)))
          exact (by ring : 5 ^ 4 * 7 ^ 18 * 419 ^ 2 * 11 ^ 2 =
            5 ^ 4 * (7 ^ 18 * (419 ^ 2 * 11 ^ 2))) ▸ hmul.trans hsub
        have hcop : (4534166740403 : ℕ).Coprime (5 ^ 4 * 7 ^ 18 * 419 ^ 2 * 11 ^ 2) := by norm_num
        have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hc18 hd1)
        exact lt_of_lt_of_le (by norm_num [B]) hle
      · have hg5_6 : 6 ≤ n.factorization 5 := by rcases he5 with ⟨k, hk⟩; omega
        have hd1 : 5 ^ 6 * 7 ^ 18 * 419 ^ 2 ∣ n := by
          have hsub : ∏ q ∈ ({5, 7, 419} : Finset ℕ), q ^ n.factorization q ∣ n := by
            have hsub_s : ({5, 7, 419} : Finset ℕ) ⊆ n.primeFactors := by
              intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
            have hdd := Finset.prod_dvd_prod_of_subset _ _ (fun q => q ^ n.factorization q) hsub_s
            rwa [prime_factorization_eq (by omega)] at hdd
          simp [Finset.prod_insert, Finset.prod_singleton] at hsub
          have hmul : 5 ^ 6 * (7 ^ 18 * 419 ^ 2) ∣
              5 ^ n.factorization 5 * (7 ^ n.factorization 7 * 419 ^ n.factorization 419) :=
            Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 hg5_6) (Nat.mul_dvd_mul (h7_18 ▸ dvd_rfl) (Nat.pow_dvd_pow 419 hg419))
          exact (by ring : 5 ^ 6 * 7 ^ 18 * 419 ^ 2 =
            5 ^ 6 * (7 ^ 18 * 419 ^ 2)) ▸ hmul.trans hsub
        have hcop : (4534166740403 : ℕ).Coprime (5 ^ 6 * 7 ^ 18 * 419 ^ 2) := by norm_num
        have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hc18 hd1)
        exact lt_of_lt_of_le (by norm_num [B]) hle

end OMA_H2_Proof

theorem OMA.solution : OMA.R_integral_abundancy_quotient_consecutive_integers_R1_H3_R1.H2 := by
  intro n hn hperf
  by_cases heven : 2 ∣ n
  · rcases OMA_H2_Proof.even_case hn hperf heven with h6 | h28 | h8
    · exact Or.inl h6
    · exact Or.inr (Or.inl h28)
    · exact Or.inr (Or.inr (Or.inl h8))
  · have hodd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    refine Or.inr (Or.inr (Or.inr ⟨hodd, ?_⟩))
    by_cases h3 : 3 ∣ n
    · exact Or.inl h3
    · right
      obtain ⟨p, hp, hpo, hp12, _, hp_spec⟩ := OMA_H2_Proof.euler_opn_coprime3 hn hperf hodd h3
      by_cases h5 : 5 ∣ n
      · by_cases h7 : 7 ∣ n
        · exact OMA_H2_Proof.case_dvd5_dvd7 hn hperf hodd h3 h5 h7 hp hp12 hp_spec
        · exact OMA_H2_Proof.case_dvd5_not_dvd7 hn hperf hodd h3 h5 h7 hp hp12 hpo hp_spec
      · exact OMA_H2_Proof.case_not_dvd5 hn hperf hodd h3 h5 hp hp_spec
