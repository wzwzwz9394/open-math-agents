import OMAReductions.R_oeis_a237203_R1_H2_R1

-- Step oeis-a237203.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a237203.R1.H2.R1
-- Credit: @benfavre

theorem OMA.solution : OMA.R_oeis_a237203_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a237203_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have h1 : OMA.S_oeis_a237203.a 3001 ≤ 194 := Nat.sInf_le ⟨by norm_num, by norm_num, ⟨480, by decide +kernel⟩⟩
  have hs : (54 : ℝ) ≤ Real.sqrt 3001 := by
    rw [show (54 : ℝ) = Real.sqrt (54 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he : Real.exp 4 ≤ 6002 := by
    have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e4]
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 4
      _ ≤ 6002 := by norm_num
  have hl : (4 : ℝ) ≤ Real.log 6002 := (Real.le_log_iff_exp_le (by norm_num)).mpr he
  have ha : (OMA.S_oeis_a237203.a 3001 : ℝ) ≤ 194 := by exact_mod_cast h1
  push_cast
  rw [show (2 : ℝ) * 3001 = 6002 by norm_num]
  nlinarith [Real.sqrt_nonneg 3001]
