import OMAStatements.S_oeis_a280411
import Mathlib

open OMA.S_oeis_a280411 PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a280411.main := by
  have s n : ∀ x y, state n (x,y) ↔ (x=0∧y=0↔2∣n) := by
    induction n <;> simp [state, rule, nbrs] <;> grind
  have t n : (a n : ℚ) = if 2∣n then 2^n*5^n else (2^n*5^n-1)/9 := by
    norm_num [a, s, sum_range_succ', ← mul_pow, show ∑ k∈range n, (10:ℚ)^(n-(k+1)) = (10^n-1)/9 by induction n <;> simp [sum_range_succ']; grind]
    grind
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  on_goal 4 => ext n; revert n
  all_goals rintro (_|_|_|_|n) <;> (try qify) <;> simp [t, A, coeff_X, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind [Even.neg_pow, Odd.neg_pow]
