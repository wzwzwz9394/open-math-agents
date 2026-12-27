import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b u t : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    7 ≤ u * t ^ 12 → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → a % 8 = (u * t ^ 12) % 8 ∧ a ^ 3 % 16 = (u * t ^ 12) ^ 5 % 16) →
    (Even (u * t ^ 12) → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = (u * t ^ 12) ^ 5 % 27 ∧
      ((u * t ^ 12) % 9 = 1 ∨ (u * t ^ 12) % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = (u * t ^ 12) % 5) →
    (5 ∣ b → a ^ 3 % 5 = (u * t ^ 12) % 5 ∧ 625 ∣ (u * t ^ 12) ^ 5 - a ^ 3) →
    (5 ∣ u * t ^ 12 → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 5

def H2 : Prop :=
  ∀ a b u t : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    7 ≤ u * t ^ 12 → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → a % 8 = (u * t ^ 12) % 8 ∧ a ^ 3 % 16 = (u * t ^ 12) ^ 5 % 16) →
    (Even (u * t ^ 12) → a % 16 = 15 ∧ 15 ≤ a ∧ 32 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ b → 81 ∣ b ^ 4 ∧ a ^ 3 % 27 = (u * t ^ 12) ^ 5 % 27 ∧
      ((u * t ^ 12) % 9 = 1 ∨ (u * t ^ 12) % 9 = 8)) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 5 % 27) →
    (¬ 5 ∣ b → (a ^ 3 + 1) % 5 = (u * t ^ 12) % 5) →
    (5 ∣ b → a ^ 3 % 5 = (u * t ^ 12) % 5 ∧ 625 ∣ (u * t ^ 12) ^ 5 - a ^ 3) →
    (5 ∣ u * t ^ 12 → 3125 ∣ a ^ 3 + b ^ 4) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 a b u t
  by_cases h : a ≤ 300
  · exact h1 a b u t h
  · exact h2 a b u t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1
