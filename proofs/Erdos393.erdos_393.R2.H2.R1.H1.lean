import OMAReductions.R_Erdos393_erdos_393_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R2_H2_R1.H1 := by
  intro C
  exact Nat.eventually_pow_lt_factorial_sub C 0
