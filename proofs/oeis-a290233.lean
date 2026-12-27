import OMAStatements.S_oeis_a290233
import Mathlib

open OMA.S_oeis_a290233 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a290233.main := by
  have s (n:ℕ) : ∀ x y : ℤ, state (n+1) x y ↔ ¬2∣x+y+n∨n<x+y∨n<x-y∨n<y-x∨n< -x-y := by
    induction n <;> unfold state <;> grind (splits := 20) [state.eq_1]
  have t n : a (n+3) = 10*a (n+1) + 1 + if 2∣n+1 then 10^(n+3) else 0 := by
    rw [a, sum_range_succ', sum_range_succ, a, mul_sum]
    congr! 3 with k h
    · grind [pow_succ 10 (n+1-k)]
    all_goals grind
  have : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 111 := by decide
  have h n : (n+2)/2 = n/2+1 := by omega
  have t n : 9*(a (n+1):ℤ) = 10^(if 2∣n then n/2+1 else n+2) - 1 := by
    induction n using Nat.twoStepInduction <;> grind
  and_intros
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|n) <;> (try simp [sq, mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C]) <;> grind
