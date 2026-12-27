import OMAReductions.R_mo_320354_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_mo_320354_R1_H1_R1

open Polynomial OMA.S_mo_320354

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → 0 < x → x < 1 → Irrational x →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) →
    ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * x) < 1 / (b : ℝ) ^ k

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → 0 < x → x < 1 → Irrational x →
    (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * x ^ 2 + (b : ℝ) * x + (c : ℝ) = 0) →
    ∀ b : ℕ, 2 ≤ b → ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∃ i : ℕ, N ≤ i ∧ Int.fract ((b : ℝ) ^ i * x) < 1 / (b : ℝ) ^ k

theorem main : H1 → H2 → OMA.R_mo_320354_R1.H1 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_mo_320354_R1_H1_R1
