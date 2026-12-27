import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R1_H2_R1.H1 := by
  intro g _ gm ge gu M
  obtain ⟨N, hN⟩ := gu M
  let A := N + 1
  have hA (i : ℕ) : A ≤ 2 ^ i * A :=
    Nat.le_mul_of_pos_left A (by positivity)
  by_contra! h
  have growth (i : ℕ) : i ≤ g (2 ^ i * A) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ha := hA i
      have hn : N + 1 ≤ 2 ^ i * A := ha
      have ne := h (2 ^ i * A) (by omega) (hN _ (by omega))
      have le := gm (show 2 ^ i * A ≤ 2 * (2 ^ i * A) by omega)
      rw [pow_succ', mul_assoc]
      omega
  have he : 1 < Real.exp 1 / 2 := by
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (A : ℝ) he
  rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hi
  have hn : N + 1 ≤ 2 ^ i * A := hA i
  have hb := (Real.exp_le_exp.mpr (show (i : ℝ) ≤ (g (2 ^ i * A) : ℝ) by
    exact_mod_cast growth i)).trans (ge _ (by omega))
  rw [← Real.exp_nat_mul, mul_one] at hi
  push_cast at hb
  exact hi.not_ge hb
