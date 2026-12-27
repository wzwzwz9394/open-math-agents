import OMAStatements.S_oeis_a290232
import Mathlib

open OMA.S_oeis_a290232 PowerSeries Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a290232.main := by
  have s (n:ℕ) : ∀ x y : ℤ, state (n+1) x y ↔ ¬2∣x+y+n∨n<x+y∨n<x-y∨n<y-x∨n< -x-y := by
    induction n <;> unfold state <;> grind (splits := 20) [state.eq_1]
  have t n : 9*(a (n+1):ℤ) = 10^(n+2) - 10^if 2∣n then n/2+1 else 0 := by
    have g m : m≤n+2 → 9*∑ k∈range m, (if state (n+1) k k then 10^k else 0) = 10^m - if 2∣n then 10^(min m (n/2+1)) else (1:ℤ) := by
      induction m <;> simp [sum_range_succ] <;> grind
    push_cast [a]
    grind
  have : a 0 = 1 := rfl
  have h n : (n+2)/2 = n/2+1 := by omega
  and_intros
  ext n; revert n
  all_goals rintro (_|_|_|_|_|_|n) <;> (try simp [sq, mul_add, mul_sub, ← mul_assoc, -eq_intCast, ← map_ofNat C]) <;> grind
