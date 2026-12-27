import OMAStatements.S_oeis_a289246
import Mathlib

open OMA.S_oeis_a289246 PowerSeries Finset


theorem OMA.solution : type_of% @OMA.S_oeis_a289246.main := by
  let r := golden
  have q : r ^ 2 = r + 1 := Real.goldenRatio_sq
  have p : 1 < r := Real.one_lt_goldenRatio
  have l : 3 / 2 < r ∧ r < 5 / 3 := by constructor <;> nlinarith
  have w k : weight k = 2 * ⌊(k + 1) * r⌋ - (k + 1) := by
    simp [weight, (by grind : r⁻¹ = r - 1), mul_sub, ← sub_sub]
    ring
  have f k (_ : k < 4) : weight k = 2 * (8 * (k + 1) / 5) - (k + 1) := by
    rw [w, Int.floor_eq_iff.2]
    interval_cases k <;> grind
  let T := (1 + X + X + X * X) * denominator
  have b : ∀ n > 1, coeff n T ≤ 2
    | n + 2, _ => by
      have k := @Int.le_floor_add ℝ _ _ _ _
      have j := @Int.le_floor_add_floor ℝ _ _ _ _
      cases neg_one_pow_eq_or ℤ n <;> simp [*, pow_succ, T, denominator, add_mul, mul_assoc] <;> grind
  refine fun m n => (n.strongRec fun n H => ?_ : 0 < a n ∧ (∀ m < n, a m < a n) ∧ ∑ i ∈ range n, a i ≤ a n).2.1 m
  have : coeff n (T * generating) = _ := congr(coeff n $((mul_assoc ..).trans congr(_ * $(mul_invOfUnit denominator 1 (by simp [denominator, f])))))
  have := H (n - 1)
  have := sum_le_sum (s := range (n - 3)) fun i _ => mul_le_mul_of_nonneg_right (b (n - i) (by grind)) (H i (by grind)).1.le
  rcases n with _ | _ | _ | n <;> simp [↓coeff_mul _ T, ↓← a.eq_1, Nat.antidiagonal_eq_image', add_assoc, sum_range_succ, coeff_X, T, denominator, add_mul, mul_assoc, f, ← mul_sum] at * <;> grind [sum_range_succ]
