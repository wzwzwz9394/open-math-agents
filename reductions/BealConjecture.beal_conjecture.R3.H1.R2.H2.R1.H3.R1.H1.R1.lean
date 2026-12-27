import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b u t j x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < u * t ^ (4 * j) → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → 16 ∣ u * t ^ (4 * j) - b ∧ b % 16 = (u * t ^ (4 * j)) % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ u * t ^ (4 * j) - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        u * t ^ (4 * j) - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ j

def H2 : Prop :=
  ∀ a b u t j x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    j.Prime → Odd j → 5 ≤ j →
    b < u * t ^ (4 * j) → 2 * j + 1 ≤ a →
    a.Coprime b → a.Coprime (u * t ^ (4 * j)) → b.Coprime (u * t ^ (4 * j)) →
    2 ≤ u * t ^ (4 * j) → (∀ v : ℕ, 1 < v → ¬ v ^ (4 * j) ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ (4 * j))) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ (4 * j))) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ (4 * j)))) →
    (Even a → 16 ∣ u * t ^ (4 * j) - b ∧ b % 16 = (u * t ^ (4 * j)) % 16) →
    (Even b → (u * t ^ (4 * j)) % 16 = 1 ∧ 17 ≤ u * t ^ (4 * j) ∧ 32 ∣ b ^ j) →
    (Even (u * t ^ (4 * j)) → b % 16 = 15 ∧ 15 ≤ b ∧ 32 ∣ a ^ 4 + b ^ j) →
    x.Coprime y → Odd y → ¬ j ∣ y → 2 * j + 1 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % (2 * j) = 1) → y % (2 * j) = 1 →
    ((¬ j ∣ a ∧ a = x * y ∧ u * t ^ (4 * j) - b = x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = y ^ 4 ∧
        (Even a → j % 16 = 1)) ∨
      (j ∣ a ∧ j * (2 * j + 1) ≤ a ∧ a = j * x * y ∧
        u * t ^ (4 * j) - b = j ^ 3 * x ^ 4 ∧
        (∑ k ∈ Finset.range j, (u * t ^ (4 * j)) ^ k * b ^ (j - 1 - k)) = j * y ^ 4)) →
    a ^ 4 + b ^ j ≠ (u * t ^ (4 * j)) ^ j

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 a b u t j x y
  by_cases h : a ≤ 300
  · exact h1 a b u t j x y h
  · exact h2 a b u t j x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H3_R1_H1_R1
