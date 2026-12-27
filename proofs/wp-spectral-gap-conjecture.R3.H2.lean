import OMAReductions.R_wp_spectral_gap_conjecture_R3
import Mathlib

-- Credit: @jmillertasirio
open MeasureTheory OMA.S_wp_spectral_gap_conjecture

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R3.H2 := by
  rintro μ _ _ n U ⟨δ, hd, gap⟩
  refine ⟨δ, hd, ?_⟩
  intro f h0
  let E := ∫ x, (f x)^2 ∂μ
  by_cases hE : 0 < E
  · let a := (Real.sqrt E)⁻¹
    have ha : a ^ 2 = E⁻¹ := by
      unfold a
      rw [inv_pow, Real.sq_sqrt hE.le]
    let g : ContinuousMap SU2 ℝ := a • f
    have hg (x) : g x = a * f x := rfl
    have hm : (∫ x, g x ∂μ) = 0 := by
      simp only [hg, integral_const_mul, h0, mul_zero]
    have hn : (∫ x, (g x)^2 ∂μ) = 1 := by
      simp only [hg, mul_pow, integral_const_mul, ha]
      exact inv_mul_cancel₀ hE.ne'
    have h := gap g hm hn
    simp only [hg, ← mul_sub, mul_pow, integral_const_mul, ha, ← Finset.mul_sum] at h
    exact (mul_comm δ E).le.trans ((le_inv_mul_iff₀ hE).mp h)
  · exact (mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.mp hE)).trans
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
