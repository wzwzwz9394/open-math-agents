import OMAReductions.R_oeis_a262597_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a262597_R1_H1_R1

open OMA.S_oeis_a262597 Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ D N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.range N).filter (fun n => D < a n)).card : ℝ) / N ≤ ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ D N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (((Finset.range N).filter (fun n => D < a n)).card : ℝ) / N ≤ ε

theorem main : H1 → H2 → OMA.R_oeis_a262597_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a262597_R1_H1_R1
