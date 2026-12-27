import OMAReductions.R_oeis_a166251_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a166251_R1_H2_R1

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (OMA.S_oeis_a166251.a n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ 9 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    (OMA.S_oeis_a166251.a n : ℝ) / (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ 9 + ε

theorem main : H1 → H2 → OMA.R_oeis_a166251_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a166251_R1_H2_R1
