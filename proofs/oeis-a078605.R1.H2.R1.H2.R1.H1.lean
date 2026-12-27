import OMAReductions.R_oeis_a078605_R1_H2_R1_H2_R1

-- Step oeis-a078605.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a078605.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ r : ℕ → ℝ, Summable (fun n => r n ^ 2) →     Summable (fun n => Real.log (1+r n) - r n) ∧ ∀ᶠ n in atTop, 0 < 1+r n

open Filter

private lemma log_err (x : ℝ) (hx : -(1/2 : ℝ) < x) :
    ‖Real.log (1+x) - x‖ ≤ 2 * x^2 := by
  have hp : 0 < 1+x := by linarith
  have hi := Real.log_le_sub_one_of_pos hp
  have lo := Real.one_sub_inv_le_log_of_pos hp
  have hi' : (1+x)⁻¹ ≤ 1-x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.log (1+x) - x ≤ 0)]
  linarith

theorem OMA.solution : OMA.R_oeis_a078605_R1_H2_R1_H2_R1.H1 := by
  intro r hr
  have bound : ∀ᶠ n in atTop, -(1/2 : ℝ) < r n := by
    filter_upwards [hr.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))] with n hn
    change r n ^ 2 < 1/4 at hn
    nlinarith [sq_nonneg (r n + 1/2)]
  constructor
  · exact (hr.mul_left 2).of_norm_bounded_eventually_nat (bound.mono fun n hn => log_err (r n) hn)
  · exact bound.mono fun n hn => by linarith
