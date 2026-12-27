import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b t : ℕ, a ≤ 300 → ∀ u v c d : ℤ,
    0 < a → 7 ≤ b → b % 6 = 1 → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 7 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 127 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 7 →
    ¬ (3 : ℤ) ∣ c → ¬ (7 : ℤ) ∣ c → d % 126 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41) →
    (Even a → (128 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 3) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ d ^ 7

def H2 : Prop :=
  ∀ a b t : ℕ, 300 < a → ∀ u v c d : ℤ,
    0 < a → 7 ≤ b → b % 6 = 1 → 0 < t →
    a.Coprime b → ¬ 3 ∣ a → ¬ 7 ∣ a →
    (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    IsCoprime c d → c ≠ 0 → 127 ≤ d.natAbs →
    (a : ℤ) = c * d → 2 * u - v = c ^ 7 →
    ¬ (3 : ℤ) ∣ c → ¬ (7 : ℤ) ∣ c → d % 126 = 1 →
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ d → q % 42 = 1 ∨ q % 42 = 41) →
    (Even a → (128 : ℤ) ∣ 2 * u - v ∧ b % 24 = 19 ∧ d % 8 = 3) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ d ^ 7

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a b t
  by_cases h : a ≤ 300
  · exact h1 a b t h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1
