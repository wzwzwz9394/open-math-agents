import OMAReductions.R_mse_470527_R1_H1_R1


theorem OMA.solution : OMA.R_mse_470527_R1_H1_R1.H1 := by
  intro ν p q hν2 hq2 hne
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hint : (1 : ℤ) ≤ |p - round ((q : ℝ) * Real.pi)| :=
    Int.one_le_abs (sub_ne_zero.mpr hne)
  have hintR : (1 : ℝ) ≤ |(p : ℝ) - (round ((q : ℝ) * Real.pi) : ℝ)| := by
    exact_mod_cast hint
  have hround : |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round ((q : ℝ) * Real.pi)
  have htri : |(p : ℝ) - (round ((q : ℝ) * Real.pi) : ℝ)| ≤
      |(q : ℝ) * Real.pi - (p : ℝ)| + |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| := by
    calc
      |(p : ℝ) - (round ((q : ℝ) * Real.pi) : ℝ)|
          = |((q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)) - ((q : ℝ) * Real.pi - (p : ℝ))| := by ring_nf
      _ ≤ |(q : ℝ) * Real.pi - (round ((q : ℝ) * Real.pi) : ℝ)| + |(q : ℝ) * Real.pi - (p : ℝ)| :=
          abs_sub _ _
      _ = _ := add_comm _ _
  have hhalf : (1 / 2 : ℝ) ≤ |(q : ℝ) * Real.pi - (p : ℝ)| := by linarith
  have hdiv : (1 : ℝ) / (2 * (q : ℝ)) ≤ |Real.pi - (p : ℝ) / (q : ℝ)| := by
    have heq : |(q : ℝ) * Real.pi - (p : ℝ)| = (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by
      calc
        |(q : ℝ) * Real.pi - (p : ℝ)| = |(q : ℝ) * (Real.pi - (p : ℝ) / (q : ℝ))| := by
          congr 1; field_simp [hqpos.ne']
        _ = (q : ℝ) * |Real.pi - (p : ℝ) / (q : ℝ)| := by
          rw [abs_mul, abs_of_pos hqpos]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [heq]
  have hrpow : (q : ℝ) ^ (-ν) ≤ (q : ℝ) ^ ((-2 : ℤ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  rw [Real.rpow_intCast, zpow_neg, zpow_two] at hrpow
  have hsq : ((q : ℝ) * (q : ℝ))⁻¹ ≤ (1 : ℝ) / (2 * (q : ℝ)) := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact (hrpow.trans hsq).trans hdiv

