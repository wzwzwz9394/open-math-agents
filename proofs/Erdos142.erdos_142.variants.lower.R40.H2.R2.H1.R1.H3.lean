import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H3 := by
  refine eventually_atTop.2 ⟨12, ?_⟩
  intro j hj
  by_cases hsmall : j < 24
  · interval_cases j <;> decide
  -- On each block of eight indices, absorb the polynomial factor into 2^(2k).
  let k := j / 8
  have h : j + 1 ≤ 8 * 2 ^ k := by
    have hk : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  calc
    _ ≤ (4 * (4 * (8 * 2 ^ k) ^ 2) * (2 ^ k) ^ 3) * (2 * 8 ^ j) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))))
    _ = 2 ^ (11 + k * 5 + 3 * j) := by
      rw [pow_add, pow_add, pow_mul, pow_mul]
      ring
    _ ≤ 2 ^ (4 + 4 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4 * 4 ^ j) ^ 2 := by
      rw [pow_add, pow_mul, mul_pow, pow_right_comm (4 : ℕ) j 2]
      norm_num
