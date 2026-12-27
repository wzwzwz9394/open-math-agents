import OMAReductions.R_oeis_a379151_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a379151_R2_H2_R1

open Finset Filter Asymptotics

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
        then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2 * k),
        if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1))| < δ
        then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a379151_R2_H2_R1
