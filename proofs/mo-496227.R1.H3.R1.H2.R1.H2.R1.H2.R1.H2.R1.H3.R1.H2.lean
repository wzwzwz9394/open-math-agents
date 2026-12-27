import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
open MeasureTheory Set

/-! On the given ray the hyperbolic cosine costs at most one power
of t. This also removes the apparent negative exponent when k = 0. -/
theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro k
  have base : IntegrableOn (fun t : ℝ =>
      t ^ ((k : ℝ)/2) * Real.exp (-(2*Real.pi)*t)) (Ioi 1) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (show -1 < (k : ℝ)/2 by linarith [Nat.cast_nonneg (α := ℝ) k])
      (show (0 : ℝ) < 1 by norm_num) (show 0 < 2*Real.pi by positivity)
    simpa only [Real.rpow_one] using h.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  apply Integrable.mono' (base.const_mul (Real.exp (2*Real.pi)))
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    have hc : Real.cosh |Real.log t| ≤ t := by
      have hlog := Real.log_nonneg ht1.le
      have he := Real.exp_le_exp.mpr (show -Real.log t ≤ Real.log t by linarith)
      rw [abs_of_nonneg hlog, Real.cosh_eq, Real.exp_log ht0]
      rw [Real.exp_log ht0] at he
      linarith
    dsimp
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ t ^ ((k : ℝ)/2-1) * Real.exp (-2*Real.pi*(t-1)) * t :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by
        rw [show -2*Real.pi*(t-1) = 2*Real.pi + -(2*Real.pi)*t by ring,
          Real.exp_add, Real.rpow_sub_one ht0.ne']
        field_simp
