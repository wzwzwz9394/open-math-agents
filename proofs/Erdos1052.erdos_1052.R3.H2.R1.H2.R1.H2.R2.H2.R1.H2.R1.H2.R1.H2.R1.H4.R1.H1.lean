import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

/-- Each distinct prime contributes at least a factor of two to the radical. -/
private theorem two_pow_distinct_le (n : ℕ) (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by
      rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod' fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn hu hc
  have h := Nat.le_trans (two_pow_distinct_le n hu.2) hn
  rw [hc] at h
  exact False.elim ((by decide : ¬ (2 ^ 13 : ℕ) ≤ 300) h)
