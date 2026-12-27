import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ a b u t j r : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → j ≠ r →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → b % 8 = (u * t ^ (4 * j)) % 8 ∧ b ^ j % 16 = (u * t ^ (4 * j)) ^ r % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 8 = 7 ∧ 7 ≤ b ∧
      (r = 3 → 26 ≤ u * t ^ (4 * j)) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧
        (u * t ^ (4 * j) = 2 → 23 ≤ r))) →
    (r = 3 → 7 ≤ u * t ^ (4 * j) ∧
      (3 ∣ b → (u * t ^ (4 * j)) % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧
        27 ∣ (u * t ^ (4 * j)) ^ 3 - a ^ 4) ∧
      (3 ∣ u * t ^ (4 * j) → 27 ∣ a ^ 4 + b ^ j)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ r

def H2 : Prop :=
  ∀ a b u t j r : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → j ≠ r →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → 2 ≤ max a b → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → b % 8 = (u * t ^ (4 * j)) % 8 ∧ b ^ j % 16 = (u * t ^ (4 * j)) ^ r % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 8 = 7 ∧ 7 ≤ b ∧
      (r = 3 → 26 ≤ u * t ^ (4 * j)) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧
        (u * t ^ (4 * j) = 2 → 23 ≤ r))) →
    (r = 3 → 7 ≤ u * t ^ (4 * j) ∧
      (3 ∣ b → (u * t ^ (4 * j)) % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧
        27 ∣ (u * t ^ (4 * j)) ^ 3 - a ^ 4) ∧
      (3 ∣ u * t ^ (4 * j) → 27 ∣ a ^ 4 + b ^ j)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 a b u t j r
  by_cases h : a ≤ 300
  · exact h1 a b u t j r h
  · exact h2 a b u t j r (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H2_R1
