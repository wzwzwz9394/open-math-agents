import OMAStatements.S_oeis_a288232
import Mathlib

open OMA.S_oeis_a288232 PowerSeries Finset


theorem OMA.solution : type_of% @OMA.S_oeis_a288232.main := by
  let r := 3 * Real.exp 1 / 5
  have l : 8 / 5 < r ∧ r < 5 / 3 := by grind [Real.exp_one_gt_d9, Real.exp_one_lt_d9]
  let T := (1 + X + X + X * X) * denominator r
  have f k (_ : k < 5) : weight r k = (8 * (k + 1) / 5 : ℤ) := congrArg _ (Int.floor_eq_iff.2 (by
    interval_cases k <;> grind))
  have b : ∀ n > 1, coeff n T ≤ 1
    | n + 2, _ => by
      have k := @Int.le_floor_add ℝ _ _ _ _
      have j := @Int.le_floor_add_floor ℝ _ _ _ _
      qify at k j
      cases neg_one_pow_eq_or ℚ n <;> simp [*, pow_succ, T, denominator, add_mul, mul_assoc, weight] <;> grind
  refine fun m n => (n.strongRec fun n H => ?_ : 0 < a r n ∧ (∀ m < n, a r m < a r n) ∧ ∑ i ∈ range n, a r i ≤ 2 * a r n).2.1 m
  have := congr(coeff n $((eq_mul_inv_iff_mul_eq (by simp [denominator, f])).2 (rfl : _ = T)))
  have := H (n - 1)
  have := sum_le_sum (s := range (n - 4)) fun i _ => mul_le_of_le_one_left (H i (by grind)).1.le (b (n - i) (by grind))
  rcases n with _ | _ | _ | _ | n <;> simp [↓coeff_mul _ T, ↓← a.eq_1, Nat.antidiagonal_eq_image', add_assoc, sum_range_succ, coeff_X, T, denominator, add_mul, mul_assoc, f] at * <;> grind [sum_range_succ]
