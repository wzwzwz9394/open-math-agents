import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b u t x y : ℕ, a ≤ 300 → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a < u * t ^ 12 → 7 ≤ b → 14 ≤ u * t ^ 12 →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ u * t ^ 12 - a ∧ a % 16 = (u * t ^ 12) % 16) →
    (Even (u * t ^ 12) → a % 8 = 7) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 3 % 27) →
    x.Coprime y → Odd y → ¬ 3 ∣ y → 7 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % 6 = 1) → y % 6 = 1 →
    ((¬ 3 ∣ b ∧ Odd b ∧ Odd x ∧ b = x * y ∧ u * t ^ 12 - a = x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = y ^ 4 ∧
        3 * (u * t ^ 12 + a) ^ 2 + x ^ 8 = 4 * y ^ 4 ∧
        (¬ 3 ∣ a → ¬ 3 ∣ u * t ^ 12 → a % 3 = 1 ∧ (u * t ^ 12) % 3 = 2 ∧
          (b % 9 = 2 ∨ b % 9 = 7))) ∨
      (3 ∣ b ∧ 21 ≤ b ∧ 58 ≤ u * t ^ 12 ∧ b = 3 * x * y ∧
        u * t ^ 12 - a = 27 * x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = 3 * y ^ 4 ∧
        (u * t ^ 12 + a) ^ 2 + 243 * x ^ 8 = 4 * y ^ 4 ∧
        (Even b → 2 ∣ x))) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 3

def H2 : Prop :=
  ∀ a b u t x y : ℕ, 300 < a → 0 < a → 0 < b → 0 < u → 0 < t → 0 < x → 0 < y →
    a < u * t ^ 12 → 7 ≤ b → 14 ≤ u * t ^ 12 →
    a.Coprime b → a.Coprime (u * t ^ 12) → b.Coprime (u * t ^ 12) →
    (∀ v : ℕ, 1 < v → ¬ v ^ 12 ∣ u) →
    ((Even a ∧ Odd b ∧ Odd (u * t ^ 12)) ∨ (Odd a ∧ Even b ∧ Odd (u * t ^ 12)) ∨
      (Odd a ∧ Odd b ∧ Even (u * t ^ 12))) →
    (Even a → (u * t ^ 12) % 8 = 1) →
    (Even b → 3 ∣ b ∧ 6 ∣ b ∧ 432 ∣ u * t ^ 12 - a ∧ a % 16 = (u * t ^ 12) % 16) →
    (Even (u * t ^ 12) → a % 8 = 7) →
    (3 ∣ u * t ^ 12 → a % 3 = 2 ∧ (b % 9 = 1 ∨ b % 9 = 8) ∧ 27 ∣ a ^ 3 + b ^ 4) →
    (3 ∣ a → 27 ∣ a ^ 3 ∧ b ^ 4 % 27 = (u * t ^ 12) ^ 3 % 27) →
    x.Coprime y → Odd y → ¬ 3 ∣ y → 7 ≤ y →
    (∀ q : ℕ, q.Prime → q ∣ y → q % 6 = 1) → y % 6 = 1 →
    ((¬ 3 ∣ b ∧ Odd b ∧ Odd x ∧ b = x * y ∧ u * t ^ 12 - a = x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = y ^ 4 ∧
        3 * (u * t ^ 12 + a) ^ 2 + x ^ 8 = 4 * y ^ 4 ∧
        (¬ 3 ∣ a → ¬ 3 ∣ u * t ^ 12 → a % 3 = 1 ∧ (u * t ^ 12) % 3 = 2 ∧
          (b % 9 = 2 ∨ b % 9 = 7))) ∨
      (3 ∣ b ∧ 21 ≤ b ∧ 58 ≤ u * t ^ 12 ∧ b = 3 * x * y ∧
        u * t ^ 12 - a = 27 * x ^ 4 ∧
        (u * t ^ 12) ^ 2 + (u * t ^ 12) * a + a ^ 2 = 3 * y ^ 4 ∧
        (u * t ^ 12 + a) ^ 2 + 243 * x ^ 8 = 4 * y ^ 4 ∧
        (Even b → 2 ∣ x))) →
    a ^ 3 + b ^ 4 ≠ (u * t ^ 12) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 a b u t x y
  by_cases h : a ≤ 300
  · exact h1 a b u t x y h
  · exact h2 a b u t x y (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H1_R2_H2_R1_H2_R1_H1_R1
