import OMAReductions.R_oeis_a194362_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a194362_R1_H1_R1.H1 := by
  intro n hn1 hle1
  have hn : n = 1 := by omega
  subst hn
  refine ⟨2, Nat.prime_two, ?_, ?_⟩
  · rw [Nat.cast_one, Real.one_rpow]
    norm_num
  · have hlog_pos : (0 : ℝ) < Real.log 95 := Real.log_pos (by norm_num)
    have hlog_le : Real.log 95 ≤ Real.log 1151 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hc1 : (1 : ℝ) ≤ Real.log 1151 / Real.log 95 :=
      (one_le_div hlog_pos).mpr hlog_le
    have h2 : ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) := by norm_num
    rw [h2]
    calc
      ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by rw [Nat.cast_ofNat, Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (Real.log 1151 / Real.log 95) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
