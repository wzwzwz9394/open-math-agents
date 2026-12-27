import OMAStatements.S_oeis_a024469
import Mathlib

open Finset PowerSeries OMA.S_oeis_a024469
theorem R (n m) (h : m ≤ n + 1) : weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
  simp only [weightedSum, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun k h => by rw [Nat.sub_add_comm, Nat.sub_add_comm] <;> grind [lucas]
theorem E (n) : a (2 * n + 2) = a (2 * n + 1) + a (2 * n) + lucas (n + 1) * lucas n ∧ a (2 * n + 3) = a (2 * n + 2) + a (2 * n + 1) + lucas (n + 2) ^ 2 := by
  have := R (2 * n) n
  have := R (2 * n + 1) (n + 1)
  simp [a, Nat.mul_add_div, weightedSum, sum_range_succ, add_assoc] at *
  grind [lucas]
theorem r (k) : a (k + 8) = a (k + 7) + 3 * a (k + 6) - 2 * a (k + 5) - 2 * a (k + 3) - 3 * a (k + 2) + a (k + 1) + a k := by
  have ⟨j, h⟩ := k.even_or_odd'
  have := E j
  have := E (j + 1)
  have := E (j + 2)
  have := E (j + 3)
  grind [lucas]
theorem OMA.solution : type_of% @OMA.S_oeis_a024469.main := by
  ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [pow_succ, mul_add, add_mul, mul_sub, sub_mul, coeff_X, -eq_intCast, ← map_ofNat C, mul_assoc, coeff_succ_X_mul, r] <;> first | ring1 | rfl
