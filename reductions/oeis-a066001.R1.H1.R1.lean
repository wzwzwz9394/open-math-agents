import OMAReductions.R_oeis_a066001_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a066001_R1_H1_R1

open OMA.S_oeis_a066001 Finset Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    |4*((∑ j ∈ range n,(Nat.digits 2 (5^j%2^(n-j))).sum : ℕ):ℝ) -
      Real.logb 10 5*(n:ℝ)^2| ≤ ε*(n:ℝ)^2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    |4*((∑ j ∈ range n,(Nat.digits 2 (5^j%2^(n-j))).sum : ℕ):ℝ) -
      Real.logb 10 5*(n:ℝ)^2| ≤ ε*(n:ℝ)^2

theorem main : H1 → H2 → OMA.R_oeis_a066001_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a066001_R1_H1_R1
