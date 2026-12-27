import OMAStatements.S_oeis_a257838
import Mathlib

open OMA.S_oeis_a257838

theorem OMA.solution : type_of% @OMA.S_oeis_a257838.main := by
  have s r j : partialSums (r + 1) (j + 1) = partialSums (r + 1) j + partialSums r (j + 1) := by
    rw [partialSums, Finset.sum_range_succ, partialSums]
  have b r : partialSums r 0 = 0 ∧ partialSums r 1 = 1 ∧ partialSums r 2 = r + 1 := by
    induction r with
    | zero => decide
    | succ r h =>
      have : partialSums (r + 1) 0 = partialSums r 0 := by simp [partialSums]
      grind
  have h r j : partialSums (r + 2) (j + 2) - 4 * partialSums (r + 1) (j + 1) - partialSums r j = (r + j + 2).choose (r + 1) - 3 * (r + j + 1).choose (r + 1) + (r + j).choose (r + 1) := by
    induction r generalizing j with
    | zero =>
      have p j : partialSums 1 j = Nat.fib (j + 2) - 1 := by simp [partialSums, Nat.fib_succ_eq_succ_sum (j + 1), Nat.cast_sum]
      induction j with
      | zero => decide
      | succ j e =>
        simp [s 1, p, partialSums.eq_1, Nat.fib_add_two] at *
        grind
    | succ r e =>
      induction j with
      | zero => grind [Nat.choose_succ_self_right]
      | succ j f =>
        have := e (j + 1)
        grind [Nat.choose_succ_succ]
  have d n : diagonal (n + 2) - 4 * diagonal (n + 1) - diagonal n = -(2 * n + 1).choose (n + 2) := by
    have := h (n + 1) n
    have := Nat.choose_symm_half n
    grind [diagonal, Nat.choose_succ_succ]
  intro t
  have := Nat.add_one_mul_choose_eq (2 * t + 1) (t + 2)
  have := Nat.choose_mul_succ_eq (2 * t + 2) (t + 3)
  rw [show 2 * t + 2 + 1 - (t + 3) = t by omega] at this
  have := d t
  have := d (t + 1)
  zify at *
  grind
