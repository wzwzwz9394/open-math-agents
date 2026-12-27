import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ a b t : ℕ, a ≤ 300 → ∀ u v c d : ℤ,
    0 < a → 2393 ≤ b → b % 6 = 1 → (b % 5 = 1 ∨ b % 5 = 4) → (b % 11 = 1 ∨ b % 11 = 3) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 5 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 29 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 5 →
    ¬ (3 : ℤ) ∣ c → ¬ (5 : ℤ) ∣ c → d % 30 = 1 → d ^ 5 % 11 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (32 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ d ^ 5

def H2 : Prop :=
  ∀ a b t : ℕ, 300 < a → ∀ u v c d : ℤ,
    0 < a → 2393 ≤ b → b % 6 = 1 → (b % 5 = 1 ∨ b % 5 = 4) → (b % 11 = 1 ∨ b % 11 = 3) → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 5 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 29 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 5 →
    ¬ (3 : ℤ) ∣ c → ¬ (5 : ℤ) ∣ c → d % 30 = 1 → d ^ 5 % 11 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 30 = 1 ∨ q % 30 = 29) →
    (2 ∣ a → (32 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 5) →
    (a : ℤ) ^ 10 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 5 →
    (t : ℤ) = v * (5 * (b : ℤ) ^ 2 - 15 * (b : ℤ) * v ^ 2 + 9 * v ^ 4) →
    (b : ℤ) ^ 2 - 9 * (b : ℤ) * v ^ 2 + 9 * v ^ 4 ≠ d ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 a b t
  by_cases h : a ≤ 300
  · exact h1 a b t h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1
