import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The Mellin bounds are adapted from the companion proof for large-height zero counting.

namespace OMA.FiroozbakhtFiniteRHLow

open Real Complex MeasureTheory Set HurwitzZeta

theorem lowStrip (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1)
    (ht : |s.im| ≤ 4) : riemannZeta s ≠ 0 := by
  intro hz
  set f := (hurwitzEvenFEPair 0).f_modif
  have hK : ∀ y > 0, 0 ≤ cosKernel 0 y - 1 := fun y hy =>
    (hasSum_nat_cosKernel₀ 0 hy).nonneg fun n => by simp [Real.exp_nonneg]
  have hf : ∀ x > 0, f x = ‖f x‖ := by
    intro x hx
    rcases lt_trichotomy x 1 with h | rfl | h
    · have : f x = ↑((x ^ (1 / 2 : ℝ))⁻¹ * (cosKernel 0 (1 / x) - 1)) := by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, hx, h, not_lt.2 h.le,
          evenKernel_functional_equation, rpow_neg hx.le]; ring
      rw [this, Complex.norm_of_nonneg]
      exact mul_nonneg (by positivity) (hK _ (by positivity))
    · simp [f, WeakFEPair.f_modif]
    · rw [show f x = ↑(cosKernel 0 x - 1) by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, h, not_lt.2 h.le,
          evenKernel_eq_cosKernel_of_zero], Complex.norm_of_nonneg (hK x hx)]
  have hI : ∀ z : ℂ, IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (z / 2 - 1) • f x‖) (Ioi 0) :=
    fun z => ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1.norm
  have hE : ∀ r : ℝ, (completedRiemannZeta₀ r).re =
      (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) / 2 := by
    intro r
    have : mellin f (r / 2) = ↑(∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) := by
      rw [mellin, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [norm_smul, ofReal_mul, ← hf x hx, norm_cpow_eq_rpow_re_of_pos hx, smul_eq_mul]
      congr 1
      simp [ofReal_cpow hx.le]
    rw [show completedRiemannZeta₀ r = mellin f (r / 2) / 2 from rfl, this]
    simp
  have hb : ‖completedRiemannZeta₀ s‖ ≤
      (completedRiemannZeta₀ 2).re + (completedRiemannZeta₀ (-1)).re := by
    have h2 := hE 2
    have h3 := hE (-1)
    push_cast at h2 h3
    rw [h2, h3, ← add_div, ← integral_add (hI 2) (hI (-1))]
    show ‖mellin f (s / 2) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hI s)
      ((hI 2).add (hI (-1))) measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, ← add_mul]
    gcongr
    rcases le_total x 1 with h | h
    · exact le_add_of_nonneg_of_le (by positivity)
        (rpow_le_rpow_of_exponent_ge hx h (by norm_num; linarith))
    · exact le_add_of_le_of_nonneg
        (rpow_le_rpow_of_exponent_le h (by norm_num; linarith)) (by positivity)
  have h3 : completedRiemannZeta₀ (-1) = completedRiemannZeta₀ 2 := by
    rw [← completedRiemannZeta₀_one_sub]; norm_num
  have h4 : (completedRiemannZeta₀ 2).re ≤ 1 / 42 := by
    have h := riemannZeta_def_of_ne_zero (two_ne_zero' ℂ)
    rw [riemannZeta_two, completedRiemannZeta_eq, Gammaℝ_def] at h
    norm_num [cpow_neg_one] at h
    have : completedRiemannZeta₀ 2 = ↑π / 6 - 1 / 2 :=
      mul_right_cancel₀ (ofReal_ne_zero.2 pi_ne_zero) (by linear_combination -h)
    rw [this]
    norm_num
    linarith [pi_lt_d4]
  have s₀ : s ≠ 0 := fun e => by simp [e] at h₀
  have s₁ : 1 - s ≠ 0 := sub_ne_zero.2 fun e => by simp [← e] at h₁
  rw [riemannZeta_def_of_ne_zero s₀, div_eq_zero_iff, completedRiemannZeta_eq] at hz
  have hΛ : completedRiemannZeta₀ s * (s * (1 - s)) = 1 := by
    linear_combination s * (1 - s) * hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h₀) +
      (1 - s) * mul_one_div_cancel s₀ + s * mul_one_div_cancel s₁
  have hn : ‖completedRiemannZeta₀ s‖ * (‖s‖ * ‖1 - s‖) = 1 := by
    rw [← norm_mul, ← norm_mul, hΛ, norm_one]
  have h5 := norm_le_abs_re_add_abs_im s
  have h6 := norm_le_abs_re_add_abs_im (1 - s)
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, abs_of_pos h₀,
    abs_of_pos (sub_pos.2 h₁)] at h5 h6
  have hc : ‖completedRiemannZeta₀ s‖ ≤ 1 / 21 := by rw [h3] at hb; linarith
  have hab : ‖s‖ * ‖1 - s‖ ≤ 81 / 4 := by
    nlinarith [mul_le_mul h5 h6 (norm_nonneg _) (by positivity), abs_nonneg s.im,
      sq_nonneg (s.re - 1 / 2)]
  linarith [mul_le_mul hc hab (by positivity) (by norm_num)]

end OMA.FiroozbakhtFiniteRHLow

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1_H1_R1.H1 :=
  OMA.FiroozbakhtFiniteRHLow.lowStrip
