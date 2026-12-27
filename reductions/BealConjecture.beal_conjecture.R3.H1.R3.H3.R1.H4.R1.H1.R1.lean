import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ a b c i j x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    a < c → 2 * i + 1 ≤ b → 16808 ≤ c ^ i →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ 2 ^ i ∣ c ^ i - b ^ j) →
    (Even b → 2 ^ j ∣ c - a ∧ 32 ∣ c - a) →
    (Even c → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ i ∣ y → 2 * i + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * i) = 1) → y % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = x * y ∧ c - a = x ^ j ∧
        (∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k)) = y ^ j) ∨
      (i ∣ b ∧ i * (2 * i + 1) ≤ b ∧ b = i * x * y ∧
        c - a = i ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k)) = i * y ^ j)) →
    a ^ i + b ^ j ≠ c ^ i

def H2 : Prop :=
  ∀ a b c i j x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < c → 0 < x → 0 < y →
    a.Coprime b → a.Coprime c → b.Coprime c →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    a < c → 2 * i + 1 ≤ b → 16808 ≤ c ^ i →
    2 ≤ c →
    ((Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨
      (Odd a ∧ Odd b ∧ Even c)) →
    (Even a → b % 8 = c % 8 ∧ 2 ^ i ∣ c ^ i - b ^ j) →
    (Even b → 2 ^ j ∣ c - a ∧ 32 ∣ c - a) →
    (Even c → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ i ∣ y → 2 * i + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * i) = 1) → y % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = x * y ∧ c - a = x ^ j ∧
        (∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k)) = y ^ j) ∨
      (i ∣ b ∧ i * (2 * i + 1) ≤ b ∧ b = i * x * y ∧
        c - a = i ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range i, c ^ k * a ^ (i - 1 - k)) = i * y ^ j)) →
    a ^ i + b ^ j ≠ c ^ i

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1.H1 := by
  intro h1 h2 a b c i j x y
  by_cases h : a ≤ 300
  · exact h1 a b c i j x y h
  · exact h2 a b c i j x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R3_H3_R1_H4_R1_H1_R1
