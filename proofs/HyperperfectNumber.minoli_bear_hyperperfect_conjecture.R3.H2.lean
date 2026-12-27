import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3

-- Step HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R3.H2
-- Credit: @ebastos
-- Proves IsHyperperfect k (p^a * q) directly from multiplicativity of sigma_1.

theorem OMA.solution :
    OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3.H2 := by
  intro k p q a hk hp hq hpq ha heq
  refine ⟨by omega, ?_, ?_⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hpa : 2 ≤ p ^ a := le_trans hp2 (Nat.le_self_pow (by omega) p)
    nlinarith
  · have hcop : Nat.Coprime (p ^ a) q :=
      (hp.coprime_iff_not_dvd.mpr fun hd =>
        hpq ((hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)).pow_left a
    have hmul : ∑ d ∈ (p ^ a * q).divisors, d =
        (∑ d ∈ (p ^ a).divisors, d) * (∑ d ∈ q.divisors, d) := by
      have hmult := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      simpa [ArithmeticFunction.sigma_apply] using hmult
    have hpa_sum : ∑ d ∈ (p ^ a).divisors, d = ∑ i ∈ Finset.range (a + 1), p ^ i := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map]
      simp
    have hq_sum : ∑ d ∈ q.divisors, d = 1 + q := by
      rw [hq.divisors, Finset.sum_pair hq.ne_one.symm]
    have hsplit : ∑ d ∈ (p ^ a * q).divisors, d =
        (∑ d ∈ (p ^ a * q).properDivisors, d) + p ^ a * q := by
      have hne : p ^ a * q ≠ 0 := (Nat.mul_pos (pow_pos hp.pos a) hq.pos).ne'
      rw [← Nat.insert_self_properDivisors hne,
        Finset.sum_insert (fun h => lt_irrefl _ (Nat.mem_properDivisors.mp h).2), add_comm]
    have hrange : ∑ i ∈ Finset.range (a + 1), p ^ i =
        (∑ i ∈ Finset.range a, p ^ i) + p ^ a :=
      Finset.sum_range_succ (fun i => p ^ i) a
    have hprop : ∑ d ∈ (p ^ a * q).properDivisors, d =
        (∑ i ∈ Finset.range (a + 1), p ^ i) + q * (∑ i ∈ Finset.range a, p ^ i) := by
      rw [hpa_sum, hq_sum, hsplit] at hmul
      have hring : (∑ i ∈ Finset.range (a + 1), p ^ i) * (1 + q) =
          (∑ i ∈ Finset.range (a + 1), p ^ i) + q * (∑ i ∈ Finset.range a, p ^ i) + p ^ a * q := by
        rw [hrange]; ring
      omega
    rw [hprop]
    exact heq
