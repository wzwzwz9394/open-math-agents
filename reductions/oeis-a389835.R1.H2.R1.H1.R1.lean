import OMAReductions.R_oeis_a389835_R1_H2_R1
import Mathlib

open OMA.S_oeis_a389835

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a389835_R1_H2_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 4366 < k → k ≤ 3000000 → k = 4367 → 87 * wt (Nat.fib k) ≤ 32 * k
def H2 : Prop := ∀ k : ℕ, 4366 < k → k ≤ 3000000 → k ≠ 4367 → 87 * wt (Nat.fib k) ≤ 32 * k
theorem main : H1 → H2 → OMA.R_oeis_a389835_R1_H2_R1.H1 := by
  intro hA hB k
  intro h1
  intro h2
  by_cases h : k = 4367
  · exact hA k h1 h2 h
  · exact hB k h1 h2 h
end OMA.R_oeis_a389835_R1_H2_R1_H1_R1
