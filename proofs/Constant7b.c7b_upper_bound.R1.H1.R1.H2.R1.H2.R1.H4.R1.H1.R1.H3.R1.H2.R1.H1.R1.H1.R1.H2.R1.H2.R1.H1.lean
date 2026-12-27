import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

open MeasureTheory Set Real
open OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

noncomputable section

private def changeVar (x : ℝ) : ℝ :=
  Real.sqrt 2 * x / Real.sqrt (1 + x ^ 4)

private def changeDeriv (x : ℝ) : ℝ :=
  Real.sqrt 2 / Real.sqrt (1 + x ^ 4) * ((1 - x ^ 4) / (1 + x ^ 4))

private theorem changeVar_hasDerivAt (x : ℝ) :
    HasDerivAt changeVar (changeDeriv x) x := by
  have h : 0 < 1 + x ^ 4 := by positivity
  have hs := Real.sqrt_pos.mpr h
  have hsq := Real.sq_sqrt h.le
  have hpow : HasDerivAt (fun t : ℝ => 1 + t ^ 4) (4 * x ^ 3) x := by
    simpa using ((hasDerivAt_id x).pow 4).const_add (1 : ℝ)
  let d := Real.sqrt (1 + x ^ 4)
  have he :
      Real.sqrt 2 * 1 * d - (Real.sqrt 2 * x) * (4 * x ^ 3 / (2 * d)) =
        Real.sqrt 2 * (1 - x ^ 4) / d := by
    apply (eq_div_iff hs.ne').mpr
    calc
      (Real.sqrt 2 * 1 * d - (Real.sqrt 2 * x) * (4 * x ^ 3 / (2 * d))) * d =
          Real.sqrt 2 * (d ^ 2 - 2 * x ^ 4) := by
        have hd : d ≠ 0 := hs.ne'
        field_simp [hd]
        ring
      _ = _ := by
        rw [show d ^ 2 = 1 + x ^ 4 from hsq]
        ring
  have hd :
      (Real.sqrt 2 * 1 * d - (Real.sqrt 2 * x) * (4 * x ^ 3 / (2 * d))) / d ^ 2 =
        changeDeriv x := by
    rw [he, show d ^ 2 = 1 + x ^ 4 from hsq]
    unfold changeDeriv
    change _ = Real.sqrt 2 / d * ((1 - x ^ 4) / (1 + x ^ 4))
    ring
  exact hd ▸ (((hasDerivAt_id x).const_mul (Real.sqrt 2)).div (hpow.sqrt h.ne') hs.ne')

private theorem changeVar_continuous : Continuous changeVar :=
  continuous_iff_continuousAt.mpr fun x => (changeVar_hasDerivAt x).continuousAt

private theorem changeDeriv_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < changeDeriv x := by
  have h : x ^ 4 < 1 := by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (4 : ℕ) ≠ 0))
  unfold changeDeriv
  exact mul_pos (by positivity) (div_pos (sub_pos.mpr h) (by positivity))

private theorem changeVar_mono : StrictMonoOn changeVar (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) changeVar_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(changeVar_hasDerivAt x).deriv]
  exact changeDeriv_pos hx

private theorem changeVar_image :
    changeVar '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 := by
  have h₀ : changeVar 0 = 0 := by simp [changeVar]
  have h₁ : changeVar 1 = 1 := by
    unfold changeVar
    rw [one_pow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num]
    exact div_self (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [changeVar_continuous.continuousOn.image_Ioo_of_strictMonoOn zero_le_one changeVar_mono, h₀, h₁]

private theorem changeVar_sqrt (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - changeVar x ^ 4) = (1 - x ^ 4) / (1 + x ^ 4) := by
  have h : x ^ 4 < 1 := by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (4 : ℕ) ≠ 0))
  have hpos : 0 < 1 + x ^ 4 := by positivity
  have hs : 0 < Real.sqrt (1 + x ^ 4) := Real.sqrt_pos.mpr hpos
  have hd4 : Real.sqrt (1 + x ^ 4) ^ 4 = (1 + x ^ 4) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt]
    positivity
  have hconst : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have he : 1 - changeVar x ^ 4 = ((1 - x ^ 4) / (1 + x ^ 4)) ^ 2 := by
    unfold changeVar
    rw [div_pow, mul_pow, hconst, hd4]
    field_simp [hpos.ne']
    ring
  rw [he, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr h.le) hpos.le)]

private theorem regularize :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) =
      Real.sqrt 2 * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4)) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x _ => (changeVar_hasDerivAt x).hasDerivWithinAt)
    (changeVar_mono.injOn.mono Set.Ioo_subset_Icc_self)
    (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4))
  rw [changeVar_image] at hsub
  rw [hsub, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [changeVar_sqrt x hx, abs_of_pos (changeDeriv_pos hx), smul_eq_mul]
  have h : x ^ 4 < 1 := by
    simpa using (pow_lt_pow_left₀ hx.2 hx.1.le (by decide : (4 : ℕ) ≠ 0))
  unfold changeDeriv
  field_simp [ne_of_gt (sub_pos.mpr h), show (1 + x ^ 4) ≠ 0 by positivity]

theorem normalized : H1 := by
  change (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4)) =
    2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, regularize]
  ring

end

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1.normalized
