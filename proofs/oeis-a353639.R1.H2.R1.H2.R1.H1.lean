import OMAReductions.R_oeis_a353639_R1_H2_R1_H2_R1

/-! Vacuous bound proof for `oeis-a353639.R1.H2.R1.H2.R1.H1`: `2 ^ 10 ≤ 2 ^ 166 ≤ n` contradicts `n ≤ 300`. -/

theorem OMA.solution : OMA.R_oeis_a353639_R1_H2_R1_H2_R1.H1 := by
  intro n _ hle _ hcard _
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hcard
  have hpow : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hle_n : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)
  have h10 : 2 ^ 10 ≤ 2 ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega
