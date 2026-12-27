import OMAReductions.R_oeis_a048670_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a048670_R1_H1_R1

open OMA.S_oeis_a048670 Filter Finset

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ (P : Finset ℕ) (r m : ℕ), (∀ p ∈ P, p.Prime) ∧
      (∏ p ∈ P, p) ≤ ⌊x⌋₊ ∧ r < ∏ p ∈ P, p ∧
      Real.log x * Real.log (Real.log x) ^ (2 - ε) ≤ ((m + 1 : ℕ) : ℝ) ∧
      ∀ i < m, ∃ p ∈ P, p ∣ r + i

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ x : ℝ in atTop,
    ∃ (P : Finset ℕ) (r m : ℕ), (∀ p ∈ P, p.Prime) ∧
      (∏ p ∈ P, p) ≤ ⌊x⌋₊ ∧ r < ∏ p ∈ P, p ∧
      Real.log x * Real.log (Real.log x) ^ (2 - ε) ≤ ((m + 1 : ℕ) : ℝ) ∧
      ∀ i < m, ∃ p ∈ P, p ∣ r + i

theorem main : H1 → H2 → OMA.R_oeis_a048670_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a048670_R1_H1_R1
