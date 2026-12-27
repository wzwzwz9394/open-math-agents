import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ u v a b : ℕ, u ≤ 300 → 0 < v → v < u → u.Coprime v →
    ¬ 7 ∣ u → ¬ 7 ∣ v → 0 < a → 337 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b ^ 3 < 7 ^ 11 * a ^ 18 → 7 ^ 11 * a ^ 18 ≤ 64 * b ^ 3 →
    u + v = 49 * a ^ 3 →
    4 * (b : ℤ) ^ 3 =
      ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 +
      7 * (7 * (a : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 →
    (Even a → b % 56 = 1) →
    (3 ∣ a → b % 42 = 1) →
    (49 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 6 →
    (u ^ 7 + v ^ 7) / (u + v) ≠ 7 * b ^ 3

def H2 : Prop :=
  ∀ u v a b : ℕ, 300 < u → 0 < v → v < u → u.Coprime v →
    ¬ 7 ∣ u → ¬ 7 ∣ v → 0 < a → 337 ≤ b → Odd b → b % 14 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 7 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 14 ∣ q - 1) →
    b ^ 3 < 7 ^ 11 * a ^ 18 → 7 ^ 11 * a ^ 18 ≤ 64 * b ^ 3 →
    u + v = 49 * a ^ 3 →
    4 * (b : ℤ) ^ 3 =
      ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 +
      7 * (7 * (a : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 →
    (Even a → b % 56 = 1) →
    (3 ∣ a → b % 42 = 1) →
    (49 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 6 →
    (u ^ 7 + v ^ 7) / (u + v) ≠ 7 * b ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 u v a b
  by_cases h : u ≤ 300
  · exact h1 u v a b h
  · exact h2 u v a b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H2_R1
