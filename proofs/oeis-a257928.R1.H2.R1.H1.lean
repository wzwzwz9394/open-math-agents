import OMAReductions.R_oeis_a257928_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a257928_R1_H2_R1.H1 := by
  intro n _ hn
  subst hn
  refine ⟨5, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  first
  | decide +kernel
  | (simp only [Nat.mul_one, Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.count_zero] <;> norm_num)
  | (norm_num [Nat.primeCounting, Nat.primeCounting', Nat.count_succ])
