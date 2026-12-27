import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H2_R1

-- Step Erdos699.erdos_699.R1.H2.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos699.erdos_699.R1.H2.R3.H1.R1.H2.R1
-- Credit: @czm111111

-- Even the smallest permitted odd part forces the exponent to be at least seven.
private lemma cubic_height {u h : ℕ} (hu : 3 ≤ u) (hc : 3 * u ^ 3 < 2 ^ h) : 7 ≤ h := by
  by_contra! hl
  have impossible : 3 * 3 ^ 3 < (2 : ℕ) ^ 6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hu 3))
      (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact (by decide : ¬ 3 * 3 ^ 3 < (2 : ℕ) ^ 6) impossible

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro h u j _ hh hu _ hc
  have := cubic_height hu hc
  omega
