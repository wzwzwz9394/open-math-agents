import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b c j x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < c → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → 16 ∣ c - b ∧ b % 16 = c % 16) →
    (Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j) →
    (Even c → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ c - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        c - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ c ^ j

def H2 : Prop :=
  ∀ a b c j x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < c → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime c → b.Coprime c →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → 16 ∣ c - b ∧ b % 16 = c % 16) →
    (Even b → c % 16 = 1 ∧ 17 ≤ c ∧ 32 ∣ b ^ j) →
    (Even c → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ c - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        c - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ c ^ j

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1.H1 := by
  intro h1 h2 a b c j x y
  by_cases h : a ≤ 300
  · exact h1 a b c j x y h
  · exact h2 a b c j x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H3_R1_H1_R1
