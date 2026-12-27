import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ a b u t i j x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    a < u * t ^ (i * j) → 2 * i + 1 ≤ b → 16808 ≤ (u * t ^ (i * j)) ^ i →
    2 ≤ u * t ^ (i * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ i ∣ (u * t ^ (i * j)) ^ i - b ^ j) →
    (Even b → 2 ^ j ∣ u * t ^ (i * j) - a ∧ 32 ∣ u * t ^ (i * j) - a) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ i ∣ y → 2 * i + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * i) = 1) → y % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = x * y ∧ u * t ^ (i * j) - a = x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = y ^ j) ∨
      (i ∣ b ∧ i * (2 * i + 1) ≤ b ∧ b = i * x * y ∧
        u * t ^ (i * j) - a = i ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = i * y ^ j)) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ i

def H2 : Prop :=
  ∀ a b u t i j x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a.Coprime b → a.Coprime (u * t ^ (i * j)) → b.Coprime (u * t ^ (i * j)) →
    i.Prime → Odd i → 3 ≤ i → j.Prime → Odd j → i < j → 5 ≤ j →
    a < u * t ^ (i * j) → 2 * i + 1 ≤ b → 16808 ≤ (u * t ^ (i * j)) ^ i →
    2 ≤ u * t ^ (i * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (i * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (i * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (i * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (i * j)))) →
    (Even a → b % 8 = (u * t ^ (i * j)) % 8 ∧ 2 ^ i ∣ (u * t ^ (i * j)) ^ i - b ^ j) →
    (Even b → 2 ^ j ∣ u * t ^ (i * j) - a ∧ 32 ∣ u * t ^ (i * j) - a) →
    (Even (u * t ^ (i * j)) → 8 ∣ a + b ∧ 2 ^ i ∣ a ^ i + b ^ j) →
    x.Coprime y → Odd y → ¬ i ∣ y → 2 * i + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * i) = 1) → y % (2 * i) = 1 →
    ((¬ i ∣ b ∧ b = x * y ∧ u * t ^ (i * j) - a = x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = y ^ j) ∨
      (i ∣ b ∧ i * (2 * i + 1) ≤ b ∧ b = i * x * y ∧
        u * t ^ (i * j) - a = i ^ (j - 1) * x ^ j ∧
        (∑ k ∈ Finset.range i, (u * t ^ (i * j)) ^ k * a ^ (i - 1 - k)) = i * y ^ j)) →
    a ^ i + b ^ j ≠ (u * t ^ (i * j)) ^ i

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1.H1 := by
  intro h1 h2 a b u t i j x y
  by_cases h : a ≤ 300
  · exact h1 a b u t i j x y h
  · exact h2 a b u t i j x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H4_R1_H1_R1
