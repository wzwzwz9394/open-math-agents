import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ u v a b : ℕ, u ≤ 300 → 0 < v → v < u → u.Coprime v →
    5 ≤ a → Odd a → 5531 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b < a ^ 6 → a ^ 24 ≤ 64 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * (b : ℤ) ^ 4 =
      ((a : ℤ) ^ 4 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (3 ∣ a → b % 9 = 2 ∨ b % 9 = 7) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ b ^ 4

def H2 : Prop :=
  ∀ u v a b : ℕ, 300 < u → 0 < v → v < u → u.Coprime v →
    5 ≤ a → Odd a → 5531 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b < a ^ 6 → a ^ 24 ≤ 64 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * (b : ℤ) ^ 4 =
      ((a : ℤ) ^ 4 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (3 ∣ a → b % 9 = 2 ∨ b % 9 = 7) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ b ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 u v a b
  by_cases h : u ≤ 300
  · exact h1 u v a b h
  · exact h2 u v a b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H2_R1
