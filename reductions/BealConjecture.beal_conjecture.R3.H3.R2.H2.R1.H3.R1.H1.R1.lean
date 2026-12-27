import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ u v a b : ℕ, u ≤ 300 → 0 < v → v < u → u.Coprime v →
    7 ≤ a → Odd a → 1201 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b < a ^ 4 → a ^ 16 ≤ 16 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * b ^ 4 + a ^ 16 = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ b ^ 4

def H2 : Prop :=
  ∀ u v a b : ℕ, 300 < u → 0 < v → v < u → u.Coprime v →
    7 ≤ a → Odd a → 1201 ≤ b → Odd b → b % 10 = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 5 ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) →
    b < a ^ 4 → a ^ 16 ≤ 16 * b ^ 4 →
    ((Even u ∧ Odd v ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 →
    4 * b ^ 4 + a ^ 16 = 5 * (u ^ 2 + v ^ 2) ^ 2 →
    (u ^ 5 + v ^ 5) / (u + v) ≠ b ^ 4

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1.H1 := by
  intro h1 h2 u v a b
  by_cases h : u ≤ 300
  · exact h1 u v a b h
  · exact h2 u v a b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1_H3_R1_H1_R1
