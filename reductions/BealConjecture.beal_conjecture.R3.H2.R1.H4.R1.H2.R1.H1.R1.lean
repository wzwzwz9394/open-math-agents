import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b c r : ℕ, a ≤ 300 → 0 < a → a < b → 697 ≤ c → 17 ∣ c →
    a.Coprime b → a.Coprime c → b.Coprime c → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    c % 16 = 1 → (¬ ∃ m : ℕ, c = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ c → 17 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29) →
    (∃ q : ℕ, q.Prime ∧ 41 ≤ q ∧ q % 8 = 1 ∧ q ∣ c) →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ c ^ r

def H2 : Prop :=
  ∀ a b c r : ℕ, 300 < a → 0 < a → a < b → 697 ≤ c → 17 ∣ c →
    a.Coprime b → a.Coprime c → b.Coprime c → r.Prime → Odd r →
    ((2 ∣ a ∧ b % 2 = 1) ∨ (2 ∣ b ∧ a % 2 = 1)) →
    c % 16 = 1 → (¬ ∃ m : ℕ, c = m ^ 2) →
    (∀ q : ℕ, q.Prime → q ∣ c → 17 ≤ q ∧ q % 8 = 1 ∧ q ≠ 29) →
    (∃ q : ℕ, q.Prime ∧ 41 ≤ q ∧ q % 8 = 1 ∧ q ∣ c) →
    ¬ (c ^ r % 5 = 0 ∨ c ^ r % 5 = 3 ∨ c ^ r % 5 = 4) →
    ¬ (c ^ r % 13 = 0 ∨ c ^ r % 13 = 7 ∨ c ^ r % 13 = 8 ∨ c ^ r % 13 = 11) →
    c ^ r % 17 ∉ ([6, 7, 10, 11] : List ℕ) →
    c ^ r % 29 ∉ ([0, 4, 5, 6, 9, 13, 22, 28] : List ℕ) →
    a ^ 4 + b ^ 4 ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 a b c r
  by_cases h : a ≤ 300
  · exact h1 a b c r h
  · exact h2 a b c r (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H2_R1_H4_R1_H2_R1_H1_R1
