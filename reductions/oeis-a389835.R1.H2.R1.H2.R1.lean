import OMAReductions.R_oeis_a389835_R1_H2_R1

/-!
Split H2 at k = 3000300.
-/

namespace OMA.R_oeis_a389835_R1_H2_R1_H2_R1

open OMA.S_oeis_a389835

def H1 : Prop :=
  ∀ k : ℕ, 3000000 < k → k ≤ 3000300 → 40 * wt (Nat.fib k) ≤ 21 * (Nat.fib k).size

def H2 : Prop :=
  ∀ k : ℕ, 3000300 < k → 40 * wt (Nat.fib k) ≤ 21 * (Nat.fib k).size

theorem main : H1 → H2 → OMA.R_oeis_a389835_R1_H2_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 3000300
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a389835_R1_H2_R1_H2_R1
