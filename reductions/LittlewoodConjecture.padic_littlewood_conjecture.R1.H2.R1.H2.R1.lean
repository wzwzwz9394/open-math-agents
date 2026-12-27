import OMAReductions.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1

/-!
Split H2 at α = 0.
-/

namespace OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ (α : ℝ), α ≤ 0 → ∀ (p : ℕ), p.Prime →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) < (p : ℝ) ^ (padicValNat p n)

def H2 : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (p : ℕ), p.Prime →
    (∃ m N₀ : ℕ, 1 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ (m : ℝ) * ((n : ℝ) * distToNearestInt (n * α))) →
    ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧
      (k : ℝ) * ((n : ℝ) * distToNearestInt (n * α)) < (p : ℝ) ^ (padicValNat p n)

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 α
  rcases le_or_gt α 0 with hle | hgt
  · exact h1 α hle
  · exact h2 α hgt

end OMA.R_LittlewoodConjecture_padic_littlewood_conjecture_R1_H2_R1_H2_R1
