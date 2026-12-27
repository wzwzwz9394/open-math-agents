import OMAReductions.R_oeis_a234366_R1

/-!
Split H1 at B = 0.
-/

namespace OMA.R_oeis_a234366_R1_H1_R1

open OMA.S_oeis_a234366
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ B : ℝ, B ≤ 0 → ∃ N : ℕ, B <
    ∑ r ∈ (Finset.range N).filter Nat.Prime, Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ N : ℕ, B <
    ∑ r ∈ (Finset.range N).filter Nat.Prime, Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a234366_R1.H1 := by
  intro h1 h2 B
  rcases le_or_gt B 0 with hle | hgt
  · exact h1 B hle
  · exact h2 B hgt

end OMA.R_oeis_a234366_R1_H1_R1
