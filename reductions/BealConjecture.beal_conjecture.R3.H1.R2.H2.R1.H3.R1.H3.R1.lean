import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ a b u t j : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j →
    a.Coprime b → a.Coprime (u * t ^ (3 * j)) → b.Coprime (u * t ^ (3 * j)) →
    7 ≤ u * t ^ (3 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (3 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (3 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (3 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (3 * j)))) →
    (Even a → b % 8 = 1) →
    (Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = (u * t ^ (3 * j)) ^ 4 % 32) →
    (Even (u * t ^ (3 * j)) → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j) →
    (3 ∣ b → a % 3 = 1 ∧ ((u * t ^ (3 * j)) % 9 = 1 ∨ (u * t ^ (3 * j)) % 9 = 8) ∧
      27 ∣ (u * t ^ (3 * j)) ^ 4 - a ^ 3) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = (u * t ^ (3 * j)) ^ 4 % 27) →
    (3 ∣ u * t ^ (3 * j) → 81 ∣ a ^ 3 + b ^ j) →
    a ^ 3 + b ^ j ≠ (u * t ^ (3 * j)) ^ 4

def H2 : Prop :=
  ∀ a b u t j : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j →
    a.Coprime b → a.Coprime (u * t ^ (3 * j)) → b.Coprime (u * t ^ (3 * j)) →
    7 ≤ u * t ^ (3 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (3 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (3 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (3 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (3 * j)))) →
    (Even a → b % 8 = 1) →
    (Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = (u * t ^ (3 * j)) ^ 4 % 32) →
    (Even (u * t ^ (3 * j)) → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j) →
    (3 ∣ b → a % 3 = 1 ∧ ((u * t ^ (3 * j)) % 9 = 1 ∨ (u * t ^ (3 * j)) % 9 = 8) ∧
      27 ∣ (u * t ^ (3 * j)) ^ 4 - a ^ 3) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = (u * t ^ (3 * j)) ^ 4 % 27) →
    (3 ∣ u * t ^ (3 * j) → 81 ∣ a ^ 3 + b ^ j) →
    a ^ 3 + b ^ j ≠ (u * t ^ (3 * j)) ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1.H3 := by
  intro h1 h2 a b u t j
  by_cases h : a ≤ 300
  · exact h1 a b u t j h
  · exact h2 a b u t j (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H3_R1
