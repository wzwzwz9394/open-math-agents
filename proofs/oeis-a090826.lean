import OMAStatements.S_oeis_a090826
import Mathlib.Tactic.LinearCombination

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Following @sntntHb and @jeanibarz (#125006). Eliminate the convolution
-- terms directly, leaving a single equation for adjacent Catalan numbers.
open OMA.S_oeis_a090826 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a090826.main := by
  have conv (m : ℕ) : a (m+2) = a m + a (m+1) + catalan (m+1) := by
    unfold a
    rw [sum_range_succ, sum_range_succ, sum_range_succ (fun j => catalan j * Nat.fib (m+1-j))]
    simp only [Nat.sub_self, Nat.fib_zero, mul_zero, add_zero,
      show m+2-(m+1) = 1 by omega, Nat.fib_one, mul_one, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show m+2-j=m-j+2 by omega, show m+1-j=m-j+1 by omega, Nat.fib_add_two, mul_add]
  have cat (m : ℕ) : (m+2) * catalan (m+1) = 2*(2*m+1)*catalan m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m)
    rw [succ_mul_catalan_eq_centralBinom (m+1), Nat.succ_mul_centralBinom_succ,
      ← succ_mul_catalan_eq_centralBinom m]
    rw [Nat.succ_eq_add_one]
    ring
  rintro (_|_|_|n) hn <;> try omega
  have c := congrArg (Nat.cast : ℕ → ℤ) (cat (n+1))
  rw [show n+3-1=n+2 by omega, show n+3-2=n+1 by omega, show n+3-3=n by omega,
    conv (n+1), conv n]
  push_cast at c ⊢
  linear_combination c
