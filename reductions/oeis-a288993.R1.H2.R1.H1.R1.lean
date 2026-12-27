import OMAReductions.R_oeis_a288993_R1_H2_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a288993_R1_H2_R1_H1_R1

open OMA.S_oeis_a288993 Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
    (∑ i ∈ Finset.range L,
      if Even i then -(OMA.S_oeis_a288993.A (i + 1) : ℝ)
      else (OMA.S_oeis_a288993.A (i + 1) : ℝ)) ≤ ε * (L : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ L : ℕ in Filter.atTop,
    (∑ i ∈ Finset.range L,
      if Even i then -(OMA.S_oeis_a288993.A (i + 1) : ℝ)
      else (OMA.S_oeis_a288993.A (i + 1) : ℝ)) ≤ ε * (L : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a288993_R1_H2_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a288993_R1_H2_R1_H1_R1
