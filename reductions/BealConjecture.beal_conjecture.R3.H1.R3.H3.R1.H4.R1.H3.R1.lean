import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ a b c i j : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ 32 ∣ c ^ 3 - b ^ j) →
    (Even b → a % 8 = c % 8 ∧ 128 ∣ c ^ 3 - a ^ i) →
    (Even c → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ c) →
    (3 ∣ a → 27 ∣ c ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8)) →
    (3 ∣ b → 27 ∣ c ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8)) →
    (3 ∣ c → 27 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ c ^ 3

def H2 : Prop :=
  ∀ a b c i j : ℕ, 300 < a → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 5 ≤ i → j.Prime → Odd j → i < j → 7 ≤ j →
    7 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ 32 ∣ c ^ 3 - b ^ j) →
    (Even b → a % 8 = c % 8 ∧ 128 ∣ c ^ 3 - a ^ i) →
    (Even c → 8 ∣ a + b ∧ 8 ∣ a ^ i + b ^ j ∧ 14 ≤ c) →
    (3 ∣ a → 27 ∣ c ^ 3 - b ^ j ∧ (b ^ j % 9 = 1 ∨ b ^ j % 9 = 8)) →
    (3 ∣ b → 27 ∣ c ^ 3 - a ^ i ∧ (a ^ i % 9 = 1 ∨ a ^ i % 9 = 8)) →
    (3 ∣ c → 27 ∣ a ^ i + b ^ j) →
    a ^ i + b ^ j ≠ c ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1.H3 := by
  intro h1 h2 a b c i j
  by_cases h : a ≤ 300
  · exact h1 a b c i j h
  · exact h2 a b c i j (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H3_R1
