import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MatrixGroups Filter Set OMA.S_mo_496227
open scoped Topology

namespace OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

private noncomputable def q (t : ℝ) : ℝ := Real.exp (-2 * Real.pi * t)

private theorem q_eq {t : ℝ} (ht : 0 < t) :
    Function.Periodic.qParam 1 (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) = (q t : ℂ) := by
  have hi : 0 < (Complex.I * (t : ℂ)).im := by simpa [Complex.mul_im] using ht
  rw [Function.Periodic.qParam, UpperHalfPlane.ofComplex_apply_of_im_pos hi, q, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  rw [mul_assoc (2 * (Real.pi : ℂ)) Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

private theorem q_tendsto : Tendsto (fun t ↦ (q t : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto q atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (show -2 * Real.pi < 0 by
          linarith [Real.pi_pos]))
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h
  · exact Eventually.of_forall fun t ↦ by
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_ne_zero, q] using
        (Real.exp_pos (-2 * Real.pi * t)).ne'

private theorem eventually_positive {k : ℕ} (f : LevelOneCuspForm k)
    (hf : IsNormalizedHeckeEigenform f) :
    ∀ᶠ t : ℝ in atTop, 0 < (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re := by
  let F := UpperHalfPlane.cuspFunction 1 (f : UpperHalfPlane → ℂ)
  have hF₀ : F 0 = 0 := CuspFormClass.cuspFunction_apply_zero f one_pos one_mem_strictPeriods_SL
  have hF₁ : deriv F 0 = 1 := by
    have hc := hf.1
    unfold fourierCoefficient at hc
    simpa [UpperHalfPlane.qExpansion_coeff, F, iteratedDeriv_one] using hc
  have hF := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
  have hd : HasDerivAt F 1 0 := hF₁ ▸ hF.differentiableAt.hasDerivAt
  have hSlope : Tendsto (fun z : ℂ ↦ z⁻¹ * F z) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    simpa only [zero_add, hF₀, sub_zero, smul_eq_mul] using hd.tendsto_slope_zero
  have hlimit : Tendsto (fun t ↦ (((q t : ℂ)⁻¹) * F (q t)).re) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto (1 : ℂ)).comp (hSlope.comp q_tendsto)
  filter_upwards [hlimit.eventually_const_lt (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ)] with t hpt ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have he := SlashInvariantFormClass.eq_cuspFunction f
    (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) one_mem_strictPeriods_SL one_ne_zero
  rw [q_eq ht₀] at he
  change 0 < (((q t : ℂ)⁻¹) * F (q t)).re at hpt
  change F (q t) = _ at he
  rw [he, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hpt
  exact pos_of_mul_pos_right hpt (inv_nonneg.mpr (Real.exp_pos _).le)

end OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open OMA.P_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro k f hf
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_positive f hf)
  refine ⟨max 2 a, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans ht)
  change 0 < t ^ ((k : ℝ) / 2 - 1) *
    (f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).re
  exact mul_pos (Real.rpow_pos_of_pos ht₀ _) (ha t ((le_max_right _ _).trans ht))
