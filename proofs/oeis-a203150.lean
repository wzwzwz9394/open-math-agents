import OMAStatements.S_oeis_a203150
import Mathlib.Tactic.LinearCombination

-- Based on @hubertgabrys (#79406). Pair adjacent digits and work in ℝ throughout.
open OMA.S_oeis_a203150

theorem OMA.solution : type_of% @OMA.S_oeis_a203150.main := by
  intro n hn
  dsimp only [a]
  have step (j : ℕ) : products (j+1) =
      ((products j).1 * digit j, (products j).2 * digit j + (products j).1) := rfl
  have pair (k : ℕ) : ((products (2*k)).1 : ℝ) = 2^k ∧
      2 * ((products (2*k)).2 : ℝ) = 3 * k * 2^k := by
    induction k with
    | zero => simp [products]
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega, step, step]
      simp [digit, Nat.add_mod, ih.1, pow_succ]
      linear_combination 2 * ih.2
  have hr : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h : √2 * √2^(2*k-1) = 2^k := by
      rw [← pow_succ', Nat.sub_add_cancel hn, pow_mul, hr]
    simp [pow_mul]
    linear_combination (1/2) * (pair k).2 - (3/2*k) * h
  · rw [step]
    simp [digit, (pair k).1, pow_succ, pow_mul, hr]
    linear_combination (1/2) * (pair k).2
