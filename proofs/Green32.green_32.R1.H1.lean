import OMAReductions.R_Green32_green_32_R1
import Mathlib
open Real

open Filter in
theorem OMA.solution : OMA.R_Green32_green_32_R1.H1 := by
  intro h
  unfold Green32.HasLargeGapDilate
  filter_upwards [h, eventually_gt_atTop 10001] with p hp hp1 hprime
  have hpR : (10001 : ℝ) < p := by exact_mod_cast hp1
  have hs : 0 < √ p := sqrt_pos.2 (by linarith)
  have hsq : √ p * √ p = p := mul_self_sqrt (by linarith)
  refine ⟨?_, ?_, fun A hA => ?_⟩
  · rw [lt_sqrt (by norm_num)]; linarith
  · nlinarith
  · rw [nat_floor_real_sqrt_eq_nat_sqrt] at hA
    obtain ⟨c, hc⟩ := hp hprime A hA
    refine ⟨c, ?_⟩
    have e : 100 * (p : ℝ) / √ p = √ ((10000 * p : ℕ) : ℝ) := by
      push_cast
      rw [sqrt_mul (by norm_num), show (10000 : ℝ) = 100 ^ 2 by norm_num,
        sqrt_sq (by norm_num)]
      field_simp
      linarith
    rw [e, nat_floor_real_sqrt_eq_nat_sqrt]
    exact hc
