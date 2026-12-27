import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ a b t : ℕ, a ≤ 300 → ∀ u v : ℤ,
    5 ≤ a → Odd a → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 29 ∣ a →
    1525878907 ≤ b → b % 12 = 1 → b % 29 = 1 → 0 < t →
    a.Coprime b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (a : ℤ) ^ 14 + 3 * v ^ 2 →
    2 * u - v = (a : ℤ) ^ 7 → v ≠ 0 → v % 2 = 1 → (v % 29 = 1 ∨ v % 29 = 28) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ 1

def H2 : Prop :=
  ∀ a b t : ℕ, 300 < a → ∀ u v : ℤ,
    5 ≤ a → Odd a → ¬ 3 ∣ a → ¬ 7 ∣ a → ¬ 29 ∣ a →
    1525878907 ≤ b → b % 12 = 1 → b % 29 = 1 → 0 < t →
    a.Coprime b → (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
    IsCoprime u v → u ^ 2 - u * v + v ^ 2 = (b : ℤ) →
    4 * (b : ℤ) = (a : ℤ) ^ 14 + 3 * v ^ 2 →
    2 * u - v = (a : ℤ) ^ 7 → v ≠ 0 → v % 2 = 1 → (v % 29 = 1 ∨ v % 29 = 28) →
    (a : ℤ) ^ 14 + 3 * (t : ℤ) ^ 2 = 4 * (b : ℤ) ^ 7 →
    (t : ℤ) = v * (7 * (b : ℤ) ^ 3 - 42 * (b : ℤ) ^ 2 * v ^ 2 +
      63 * (b : ℤ) * v ^ 4 - 27 * v ^ 6) →
    (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 ≠ 1

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a b t
  by_cases h : a ≤ 300
  · exact h1 a b t h
  · exact h2 a b t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1_R1
