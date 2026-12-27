import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ a b c j r : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → j ≠ r →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ r % 16) →
    (Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j) →
    (Even c → b % 8 = 7 ∧ 7 ≤ b ∧
      (r = 3 → 26 ≤ c) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧
        (c = 2 → 23 ≤ r))) →
    (r = 3 → 7 ≤ c ∧
      (3 ∣ b → c % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧
        27 ∣ c ^ 3 - a ^ 4) ∧
      (3 ∣ c → 27 ∣ a ^ 4 + b ^ j)) →
    a ^ 4 + b ^ j ≠ c ^ r

def H2 : Prop :=
  ∀ a b c j r : ℕ, 300 < a → 0 < a → 0 < b → 0 < c →
    j.Prime → Odd j → 5 ≤ j → r.Prime → Odd r → j ≠ r →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 ≤ c → 2 ≤ max a b →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ b ^ j % 16 = c ^ r % 16) →
    (Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j) →
    (Even c → b % 8 = 7 ∧ 7 ≤ b ∧
      (r = 3 → 26 ≤ c) ∧
      (5 ≤ r → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j ∧
        (c = 2 → 23 ≤ r))) →
    (r = 3 → 7 ≤ c ∧
      (3 ∣ b → c % 3 = 1 ∧ (a % 9 = 1 ∨ a % 9 = 8) ∧
        27 ∣ c ^ 3 - a ^ 4) ∧
      (3 ∣ c → 27 ∣ a ^ 4 + b ^ j)) →
    a ^ 4 + b ^ j ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1.H2 := by
  intro h1 h2 a b c j r
  by_cases h : a ≤ 300
  · exact h1 a b c j r h
  · exact h2 a b c j r (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H2_R1
