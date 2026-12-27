import OMAReductions.R_oeis_a195100_R1_H1_R1


theorem OMA.solution : OMA.R_oeis_a195100_R1_H1_R1.H1 := by
  intro K x hK1 hx3 p hlo hhi
  have hx0 : 0 ≤ x := by linarith
  have hm3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor hx3
  have hmx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxm1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hploR : (⌊x⌋₊ : ℝ) + 1 < (p : ℝ) := by exact_mod_cast hlo
  refine ⟨hxm1.trans hploR, ?_⟩
  have hpow : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ x :=
    (show ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hpow).trans hmx
  have hlog : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hpowR
    simpa [Real.log_pow] using h
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ hln2).mpr hlog
  have hsq : ((Nat.log 2 ⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
  have hphiR : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) + (K : ℝ) * ((Nat.log 2 ⌊x⌋₊ : ℝ)) ^ 2 := by
    exact_mod_cast hhi
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg K)
  have heq : (K : ℝ) * (Real.log x / Real.log 2) ^ 2 =
      ((K : ℝ) / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by ring
  linarith

