import OMAReductions.R_oeis_a342916_R1_H1_R1_H1_R1

/-!
Vacuous proof of `OMA.R_oeis_a342916_R1_H1_R1_H1_R1.H1`: any `n` with at least 11
distinct prime factors satisfies `n ≥ 2 ^ 11 = 2048 > 300`.
-/

theorem OMA.solution : OMA.R_oeis_a342916_R1_H1_R1_H1_R1.H1 := by
  intro n hle _ _ hcard _
  exfalso
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at hcard
  have hpow : 2 ^ 11 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
  have hprod : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdvd : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  omega
