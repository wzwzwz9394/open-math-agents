import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a b t : ℕ, a ≤ 300 → ∀ u x y : ℤ,
    0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 5 * x * y → 0 < x * y →
    IsCoprime u x → IsCoprime x y →
    ¬ (3 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ y → ¬ (11 : ℤ) ∣ y →
    (2 : ℤ) ∣ x → u % 2 = 1 → b % 24 = 1 → y % 240 = 1 →
    (u % 25 = 1 ∨ u % 25 = 7 ∨ u % 25 = 18 ∨ u % 25 = 24) →
    (b % 25 = 1 ∨ b % 25 = 24) →
    (b % 11 = 1 ∨ b % 11 = 7) →
    (b % 11 = 1 → (11 : ℤ) ∣ x) →
    (b % 11 = 7 → ¬ (11 : ℤ) ∣ x) →
    y ^ 5 % 2187 = (b : ℤ) ^ 2 % 2187 → y ^ 5 % 625 = (b : ℤ) ^ 2 % 625 →
    (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10 →
    y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20 →
    y ^ 5 ≠ u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20

def H2 : Prop :=
  ∀ a b t : ℕ, 300 < a → ∀ u x y : ℤ,
    0 < a → 7 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    (a : ℤ) = 5 * x * y → 0 < x * y →
    IsCoprime u x → IsCoprime x y →
    ¬ (3 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ u → ¬ (5 : ℤ) ∣ y → ¬ (11 : ℤ) ∣ y →
    (2 : ℤ) ∣ x → u % 2 = 1 → b % 24 = 1 → y % 240 = 1 →
    (u % 25 = 1 ∨ u % 25 = 7 ∨ u % 25 = 18 ∨ u % 25 = 24) →
    (b % 25 = 1 ∨ b % 25 = 24) →
    (b % 11 = 1 ∨ b % 11 = 7) →
    (b % 11 = 1 → (11 : ℤ) ∣ x) →
    (b % 11 = 7 → ¬ (11 : ℤ) ∣ x) →
    y ^ 5 % 2187 = (b : ℤ) ^ 2 % 2187 → y ^ 5 % 625 = (b : ℤ) ^ 2 % 625 →
    (b : ℤ) = u ^ 2 - 16875 * u * x ^ 5 + 284765625 * x ^ 10 →
    y ^ 5 = (b : ℤ) ^ 2 - 854296875 * (b : ℤ) * x ^ 10 + 145964630126953125 * x ^ 20 →
    y ^ 5 ≠ u ^ 4 - 33750 * u ^ 3 * x ^ 5 + 4805419921875 * u * x ^ 15 -
      16218292236328125 * x ^ 20

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 a b t
  by_cases h : a ≤ 300
  · exact h1 a b t h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1_H3_R1_H1_R1_H1_R1
