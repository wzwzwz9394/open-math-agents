import OMAReductions.R_oeis_a305237_R1

/-!
Split H3 at j = 300.
-/

namespace OMA.R_oeis_a305237_R1_H3_R1

open OMA.S_oeis_a305237

def H1 : Prop :=
  ∀ j q e : ℕ, j ≤ 300 → 6 ≤ j → q.Prime → 2 ≤ e → 3 ^ j ≠ 2 * q ^ e + 1

def H2 : Prop :=
  ∀ j q e : ℕ, 300 < j → 6 ≤ j → q.Prime → 2 ≤ e → 3 ^ j ≠ 2 * q ^ e + 1

theorem main : H1 → H2 → OMA.R_oeis_a305237_R1.H3 := by
  intro h1 h2 j q e
  by_cases h : j ≤ 300
  · exact h1 j q e h
  · exact h2 j q e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a305237_R1_H3_R1
