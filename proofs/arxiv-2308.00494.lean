import OMAStatements.S_arxiv_2308_00494
open OMA.S_arxiv_2308_00494 Real

-- Bound the reciprocal weight by Cauchy-Schwarz; both inequalities compare a and b after writing the quotient as one power.
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00494.main := by
  intro v n δ χ l f K M k d e c g h i w a b
  have p := sub_pos.2 i
  have q := sub_pos.2 h
  have B : 0 < bracket v := by unfold bracket; positivity
  have W : 0 < w := by dsimp only [w, weight]; split_ifs <;> positivity
  have E : w⁻¹ ≤ √(1 + ‖n‖ ^ 2) * bracket v ^ l := by
    dsimp only [w, weight]
    rw [rpow_neg B.le]
    split_ifs
    · rw [inv_inv]
      exact le_mul_of_one_le_left (by positivity) (by simp)
    · rw [inv_div, div_inv_eq_mul]
      gcongr
      · nlinarith
      · refine (mul_le_of_le_one_right (sq_nonneg _) g).trans ?_
        rw [div_pow, bracket, sq_sqrt (by positivity), div_le_iff₀ (by positivity), ← sq_abs]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v n) 2]
  have A : 0 ≤ a := le_max_right _ _
  have D : 0 ≤ b := le_max_right _ _
  have F : a ≤ b := by dsimp only [a, b, level]; gcongr
  constructor
  · rw [← mul_rpow q.le W.le, mul_div_assoc, ← div_rpow D (by positivity)]
    obtain j | j := A.eq_or_lt
    · simp [← j]
    · exact le_mul_of_one_le_right A (one_le_rpow ((one_le_div (by positivity)).2 (by grind [level])) p.le)
  · calc
      _ = w⁻¹ ^ (k - 1) * b ^ (k - 1) * a / (K - M) ^ (k - 1) := by rw [inv_rpow W.le]; field_simp
      _ ≤ (√(1 + ‖n‖ ^ 2) * bracket v ^ l) ^ (k - 1) * b ^ (k - 1) * b / (K - M) ^ (k - 1) := by gcongr
      _ = _ := by rw [mul_rpow (by positivity) (by positivity), ← rpow_mul B.le, mul_assoc _ (b ^ _), ← rpow_add_one' D (by linarith), sub_add_cancel]
