import OMAStatements.S_oeis_a286519
import Mathlib

-- Credit: @grp06.
-- Source: https://oeis.org/A286519 (OEIS Foundation, CC BY-SA 4.0).
open OMA.S_oeis_a286519 PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a286519.main := by
  have s n : ∀ x y, state (n+1) (x,y) ↔ x< -1∨1<x∨y< -1∨1<y∨x=0∧y=0∨n=0∧x≠0∧y≠0∨1<n := by
    induction n <;> intro x y <;> rw [state, rule] <;> simp [nbrs, List.countP_cons] <;> grind [state.eq_1]
  have t n : (a (n+3) : ℚ) = (10^(n+4)-1)/9 := by induction n <;> simp_all [a, sum_range_succ'] <;> grind
  have : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 101 := by decide
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  and_intros
  ext n; revert n
  all_goals rintro (_|_|_|_|_|n) <;> (try qify) <;> simp [*, A, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
