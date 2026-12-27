import OMAReductions.R_oeis_a056851_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n k hn hk _ _ _ _ _
  exact ne_of_lt (calc
    n^3 - n ≤ n^3 := Nat.sub_le _ _
    _ ≤ 300^3 := Nat.pow_le_pow_left hn _
    _ < (11 : ℕ).factorial := by decide
    _ ≤ k.factorial := Nat.factorial_le (by omega))
