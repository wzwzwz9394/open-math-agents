import OMAStatements.S_mo_250894
import Mathlib

open MeasureTheory
open scoped ContDiff ENat

theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC_pos, hC⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let A : ℝ := ∫ y : ℝ, φ y ^ 2
  let B : ℝ := ∫ y : ℝ, deriv φ y ^ 2
  have hA : 0 < A := (φ.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)) (fun y => sq_nonneg _)
    (pow_ne_zero 2 (φ.pos_of_mem_ball (Metric.mem_ball_self φ.rOut_pos)).ne')
  have hB : 0 ≤ B := integral_nonneg fun y => sq_nonneg _
  obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 * (2 * C * (B + 1)) = A :=
    ⟨√(A / (2 * C * (B + 1))), Real.sqrt_pos.2 (by positivity),
      by rw [Real.sq_sqrt (by positivity)]; exact div_mul_cancel₀ _ (by positivity)⟩
  have hs : ∀ f : ℝ → ℝ, a * ∫ x, f (a * x) = ∫ y, f y := fun f => by
    rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.2 ha),
      mul_inv_cancel_left₀ ha.ne']
  have hI : a * ∫ x : ℝ, φ (a * x) ^ 2 = A := hs fun y => φ y ^ 2
  have hJ : a * ∫ x : ℝ, deriv φ (a * x) ^ 2 = B := hs fun y => deriv φ y ^ 2
  have h2 : ∫ x : ℝ, deriv (fun x => φ (a * x)) x ^ 2 = a * B := by
    simp only [deriv_comp_mul_left, smul_eq_mul, mul_pow, integral_const_mul]
    linear_combination a * hJ
  have hineq := hC (fun x => φ (a * x)) (φ.contDiff.comp (contDiff_const.mul contDiff_id))
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne'))
  rw [h2] at hineq
  nlinarith [mul_le_mul_of_nonneg_left hineq ha.le,
    mul_pos (pow_pos ha 2) (show 0 < C * B + 2 * C + B by positivity)]
