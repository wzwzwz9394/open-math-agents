import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ a b c j : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c →
    j.Prime → Odd j → 5 ≤ j →
    a.Coprime b → a.Coprime c → b.Coprime c →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = 1) →
    (Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = c ^ 4 % 32) →
    (Even c → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j) →
    (3 ∣ b → a % 3 = 1 ∧ (c % 9 = 1 ∨ c % 9 = 8) ∧
      27 ∣ c ^ 4 - a ^ 3) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = c ^ 4 % 27) →
    (3 ∣ c → 81 ∣ a ^ 3 + b ^ j) →
    a ^ 3 + b ^ j ≠ c ^ 4

def H2 : Prop :=
  ∀ a b c j : ℕ, 300 < a → 0 < a → 0 < b → 0 < c →
    j.Prime → Odd j → 5 ≤ j →
    a.Coprime b → a.Coprime c → b.Coprime c →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = 1) →
    (Even b → a % 16 = 1 ∧ 32 ∣ b ^ j ∧ a ^ 3 % 32 = c ^ 4 % 32) →
    (Even c → 8 ∣ a + b ∧ 16 ∣ a ^ 3 + b ^ j) →
    (3 ∣ b → a % 3 = 1 ∧ (c % 9 = 1 ∨ c % 9 = 8) ∧
      27 ∣ c ^ 4 - a ^ 3) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ j % 27 = c ^ 4 % 27) →
    (3 ∣ c → 81 ∣ a ^ 3 + b ^ j) →
    a ^ 3 + b ^ j ≠ c ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1.H3 := by
  intro h1 h2 a b c j
  by_cases h : a ≤ 300
  · exact h1 a b c j h
  · exact h2 a b c j (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H3_R1
