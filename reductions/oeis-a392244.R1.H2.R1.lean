import OMAReductions.R_oeis_a392244_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a392244_R1_H2_R1

open OMA.S_oeis_a392244
open Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (2 + ε) * (c n : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (2 + ε) * (c n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a392244_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a392244_R1_H2_R1
