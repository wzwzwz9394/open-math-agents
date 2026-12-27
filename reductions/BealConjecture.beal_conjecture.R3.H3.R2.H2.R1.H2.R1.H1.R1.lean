import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ u v a b : ℕ, u ≤ 300 → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ a → 1381 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b ^ 3 < 78125 * a ^ 12 → 78125 * a ^ 12 ≤ 16 * b ^ 3 →
    u + v = 25 * a ^ 3 →
    4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even a → b % 40 = 1) →
    (3 ∣ a → b % 30 = 1) →
    (25 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * b ^ 3

def H2 : Prop :=
  ∀ u v a b : ℕ, 300 < u → 0 < v → v < u → u.Coprime v →
    ¬ 5 ∣ u → ¬ 5 ∣ v → 3 ≤ a → 1381 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b ^ 3 < 78125 * a ^ 12 → 78125 * a ^ 12 ≤ 16 * b ^ 3 →
    u + v = 25 * a ^ 3 →
    4 * b ^ 3 + 78125 * a ^ 12 = (u ^ 2 + v ^ 2) ^ 2 →
    (Even a → b % 40 = 1) →
    (3 ∣ a → b % 30 = 1) →
    (25 : ℤ) ∣ (b : ℤ) ^ 3 - (v : ℤ) ^ 4 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * b ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 u v a b
  by_cases h : u ≤ 300
  · exact h1 u v a b h
  · exact h2 u v a b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H2_R1_H1_R1
