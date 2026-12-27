import OMAReductions.R_oeis_a349366_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a349366_R1_H2_R1

open OMA.S_oeis_a349366

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ N : ℕ, ∃ n ≥ N, (Real.log (Nat.nth Nat.Prime n)) ^ (2 - ε) < (primeGap n : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ N : ℕ, ∃ n ≥ N, (Real.log (Nat.nth Nat.Prime n)) ^ (2 - ε) < (primeGap n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a349366_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a349366_R1_H2_R1
