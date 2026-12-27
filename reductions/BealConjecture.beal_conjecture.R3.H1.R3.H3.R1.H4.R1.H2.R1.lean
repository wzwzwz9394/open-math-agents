import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ a b c i j x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    b < c → 2 * j + 1 ≤ a → 1332 ≤ c ^ j →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → 2 ^ i ∣ c - b ∧ 8 ∣ c - b ∧
      (5 ≤ i → 32 ∣ c - b)) →
    (Even b → a % 8 = c % 8 ∧ 2 ^ j ∣ c ^ j - a ^ i) →
    (Even c → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ c - b = x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ i) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        c - b = j ^ (i - 1) * x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ i)) →
    a ^ i + b ^ j ≠ c ^ j

def H2 : Prop :=
  ∀ a b c i j x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    b < c → 2 * j + 1 ≤ a → 1332 ≤ c ^ j →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → 2 ^ i ∣ c - b ∧ 8 ∣ c - b ∧
      (5 ≤ i → 32 ∣ c - b)) →
    (Even b → a % 8 = c % 8 ∧ 2 ^ j ∣ c ^ j - a ^ i) →
    (Even c → 8 ∣ a + b ∧ 2 ^ j ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ c - b = x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = y ^ i) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        c - b = j ^ (i - 1) * x ^ i ∧
        (∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k)) = j * y ^ i)) →
    a ^ i + b ^ j ≠ c ^ j

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1.H2 := by
  intro h1 h2 a b c i j x y
  by_cases h : a ≤ 300
  · exact h1 a b c i j x y h
  · exact h2 a b c i j x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H2_R1
