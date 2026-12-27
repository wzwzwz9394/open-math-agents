import OMAReductions.R_oeis_a136612_R1_H1_R1


theorem OMA.solution : OMA.R_oeis_a136612_R1_H1_R1.H1 := by
  intro n hn2
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hp : n < Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have hleR : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by
    exact_mod_cast hpow.trans hp.le
  have hlog : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := by
    have h := Real.log_le_log (by positivity) hleR
    simpa [Real.log_pow] using h
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (Nat.nth Nat.Prime n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hln2).mpr hlog
  have hsq : ((Nat.log 2 n : ℝ)) ^ 2 ≤ (Real.log (Nat.nth Nat.Prime n : ℝ) / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
  calc
    ((Nat.log 2 n : ℝ)) ^ 2 ≤ (Real.log (Nat.nth Nat.Prime n : ℝ) / Real.log 2) ^ 2 := hsq
    _ = (1 / (Real.log 2) ^ 2) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 := by ring

