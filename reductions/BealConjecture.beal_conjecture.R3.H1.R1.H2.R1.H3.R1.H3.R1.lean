import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ a b c i j r : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → (r.Prime ∧ Odd r) →
    i < j → r ≠ i → r ≠ j →
    ((i = 3 ∧ 5 ≤ r) ∨ (r = 3 ∧ 5 ≤ i ∧ 7 ≤ j)) →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) →
    (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32) →
    (Even c → 8 ∣ a + b) →
    (a + b) % 3 = c % 3 →
    (3 ∣ a → b ^ j % 27 = c ^ r % 27) →
    (3 ∣ b → a ^ i % 27 = c ^ r % 27) →
    (3 ∣ c → (a ^ i + b ^ j) % 27 = 0) →
    a ^ i + b ^ j ≠ c ^ r

def H2 : Prop :=
  ∀ a b c i j r : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → a.Coprime b →
    (i.Prime ∧ Odd i) → (j.Prime ∧ Odd j ∧ 5 ≤ j) → (r.Prime ∧ Odd r) →
    i < j → r ≠ i → r ≠ j →
    ((i = 3 ∧ 5 ≤ r) ∨ (r = 3 ∧ 5 ≤ i ∧ 7 ≤ j)) →
    (a.Coprime c ∧ b.Coprime c) → (2 ≤ c ∧ 2 ≤ max a b) →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8) →
    (Even b → a % 8 = c % 8 ∧ a ^ i % 32 = c ^ r % 32) →
    (Even c → 8 ∣ a + b) →
    (a + b) % 3 = c % 3 →
    (3 ∣ a → b ^ j % 27 = c ^ r % 27) →
    (3 ∣ b → a ^ i % 27 = c ^ r % 27) →
    (3 ∣ c → (a ^ i + b ^ j) % 27 = 0) →
    a ^ i + b ^ j ≠ c ^ r

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 a b c i j r
  by_cases h : a ≤ 300
  · exact h1 a b c i j r h
  · exact h2 a b c i j r (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H3_R1_H3_R1
