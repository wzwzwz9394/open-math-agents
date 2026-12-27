import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2

/-!
Split H2 at x₁ = 300.
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2_H2_R1

def H1 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, x₁ ≤ 300 → 0 < x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ < y → 312 < y → y < x₁ + x₂ + x₃ →
    Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 →
    ((5 ∣ x₃ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₂ ∧ 625 ∣ x₁ + x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₁ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₂ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₁)) →
    30 ∣ (x₁ + x₂ + x₃ - y) →
    30 ∣ (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) →
    (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y))) →
    (11 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 11 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 11 ∣ x₂ ^ 5 + x₃ ^ 5) →
    (∀ a b q : ℕ, q.Prime → b < a → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 - b ^ 5) / (a - b) → q = 5 ∨ q % 5 = 1) →
    (∀ a b q : ℕ, q.Prime → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 + b ^ 5) / (a + b) → q = 5 ∨ q % 5 = 1) →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

def H2 : Prop :=
  ∀ x₁ x₂ x₃ y : ℕ, 300 < x₁ → 0 < x₁ → x₁ ≤ x₂ → x₂ ≤ x₃ → x₃ < y → 312 < y → y < x₁ + x₂ + x₃ →
    Nat.gcd x₁ (Nat.gcd x₂ (Nat.gcd x₃ y)) = 1 →
    ((5 ∣ x₃ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₂ ∧ 625 ∣ x₁ + x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₁ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ y ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ 625 ∣ x₂ + x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₂ ∧ ¬ 5 ∣ x₃ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₃) ∨
     (5 ∣ x₁ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₂ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₂) ∨
     (5 ∣ x₂ ∧ 5 ∣ x₃ ∧ ¬ 5 ∣ x₁ ∧ ¬ 5 ∣ y ∧ 625 ∣ y - x₁)) →
    30 ∣ (x₁ + x₂ + x₃ - y) →
    30 ∣ (x₁ + x₂) * (x₁ + x₃) * (x₂ + x₃) *
      (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) →
    (∀ p ∈ ({5, 11, 41, 71, 101} : Finset ℕ), ((p ∣ x₁ ↔ p ∣ x₂) ↔ (p ∣ x₃ ↔ p ∣ y))) →
    (11 ∣ x₁ ^ 5 + x₂ ^ 5 ∨ 11 ∣ x₁ ^ 5 + x₃ ^ 5 ∨ 11 ∣ x₂ ^ 5 + x₃ ^ 5) →
    (∀ a b q : ℕ, q.Prime → b < a → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 - b ^ 5) / (a - b) → q = 5 ∨ q % 5 = 1) →
    (∀ a b q : ℕ, q.Prime → ¬ (q ∣ a ∧ q ∣ b) →
      q ∣ (a ^ 5 + b ^ 5) / (a + b) → q = 5 ∨ q % 5 = 1) →
    x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2.H2 := by
  intro h1 h2 x₁ x₂ x₃ y
  by_cases h : x₁ ≤ 300
  · exact h1 x₁ x₂ x₃ y h
  · exact h2 x₁ x₂ x₃ y (Nat.lt_of_not_ge h)

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2_H2_R1
