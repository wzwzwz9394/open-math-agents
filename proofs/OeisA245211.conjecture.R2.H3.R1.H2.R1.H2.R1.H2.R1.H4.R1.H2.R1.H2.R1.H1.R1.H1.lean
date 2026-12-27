import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hn _ h
  have hc : 9 ≤ n.primeFactors.card := by omega
  have hp : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
  have hn0 : 0 < n := by
    by_contra hz
    have e : n = 0 := by omega
    simp [e] at hc
  have hbound := hp.trans (Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n))
  have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hc
  omega
