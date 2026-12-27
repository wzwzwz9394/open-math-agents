import OMAReductions.R_oeis_a296179_R1_H2_R1_H2_R1

theorem oma_leaf_oeis_a296179_R1_H2_R1_H2_R1_H2 : ∀ k : ℕ, 1 ≤ k →
    2 * (k : ℝ) * Real.sqrt k * (Real.arctan (1 / Real.sqrt (k : ℕ)) -
      Real.arctan (1 / Real.sqrt ((k + 1 : ℕ) : ℝ))) ≤ 1 := by
  intro k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set s := Real.sqrt (k : ℝ) with hs
  set t := Real.sqrt ((k + 1 : ℕ) : ℝ) with ht
  have s2 : s ^ 2 = k := Real.sq_sqrt (by linarith)
  have t2 : t ^ 2 = k + 1 := by rw [ht, Real.sq_sqrt (by positivity)]; push_cast; ring
  have s1 : 1 ≤ s := by rw [hs]; simpa using Real.sqrt_le_sqrt hk1
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have st : s ≤ t := by nlinarith
  set z := (t - s) / (s * t + 1) with hz
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by positivity)
  have hbz : 1 / t * z < 1 := by
    rw [hz, div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith
  have tpos : 0 < t := by linarith
  have key : Real.arctan (1 / s) = Real.arctan (1 / t) + Real.arctan z := by
    rw [Real.arctan_add hbz]
    have e : 1 / t + z = 1 / s * (1 - 1 / t * z) := by
      rw [hz]; field_simp; ring
    rw [e, mul_div_assoc, div_self (by linarith), mul_one]
  have az : Real.arctan z ≤ z := by
    have h := Real.le_tan (Real.arctan_nonneg.mpr hz0) (Real.arctan_lt_pi_div_two z)
    rwa [Real.tan_arctan] at h
  rw [key, add_sub_cancel_left]
  have hzb : 2 * (k : ℝ) * s * z ≤ 1 := by
    rw [hz, ← s2]
    rw [mul_div_assoc', div_le_one (by positivity)]
    nlinarith [sq_nonneg (t - s)]
  calc 2 * (k : ℝ) * s * Real.arctan z ≤ 2 * (k : ℝ) * s * z :=
        mul_le_mul_of_nonneg_left az (by positivity)
    _ ≤ 1 := hzb
theorem OMA.solution : OMA.R_oeis_a296179_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a296179_R1_H2_R1_H2_R1.H2
  exact oma_leaf_oeis_a296179_R1_H2_R1_H2_R1_H2
