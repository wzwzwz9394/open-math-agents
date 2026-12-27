import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace Mo496227H1

open MatrixGroups Set OMA.S_mo_496227

private lemma qParam_I_mul {t : ℝ} (ht : 0 < t) :
    Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)) : ℂ) =
      (Real.exp (-2 * Real.pi * t) : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simpa using ht
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_exp]
  congr 1
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (t : ℂ)) * hI

private lemma hasSum_qExpansion_I_mul {k : ℕ} (f : LevelOneCuspForm k) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ fourierCoefficient f m *
      (Real.exp (-2 * Real.pi * (m : ℕ) * t) : ℂ))
      (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) := by
  have hq := ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL
    (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))
  refine hq.congr_fun fun m ↦ ?_
  change (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff m * _ = _
  rw [qParam_I_mul ht, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 3
  ring

theorem main_proof : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro k f
  have h0 : fourierCoefficient f 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
  constructor
  · have hs : Summable (fun m : ℕ ↦
        ‖fourierCoefficient f m * (Real.exp (-2 * Real.pi * (m : ℕ) * (1 / 2)) : ℂ)‖) :=
      (hasSum_qExpansion_I_mul f (by norm_num : (0 : ℝ) < 1 / 2)).summable.norm
    have hs1 : Summable (fun n : ℕ ↦
        ‖fourierCoefficient f (n + 1) * (Real.exp (-2 * Real.pi * (n + 1 : ℕ) * (1 / 2)) : ℂ)‖) :=
      (summable_nat_add_iff 1).2 hs
    refine hs1.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (Real.exp_pos _).le
  · intro t ht
    have ht0 : 0 < t := zero_lt_one.trans (mem_Ioi.mp ht)
    have hre : HasSum
        (fun m : ℕ ↦ (fourierCoefficient f m).re * Real.exp (-2 * Real.pi * (m : ℕ) * t))
        (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re := by
      refine (Complex.reCLM.hasSum (hasSum_qExpansion_I_mul f ht0)).congr_fun fun m ↦ ?_
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    have hshift := (hasSum_nat_add_iff' 1).2 hre
    simpa [h0] using hshift

end Mo496227H1

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  Mo496227H1.main_proof
