import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ p u v w : ℕ, p ≤ 300 → p.Prime → 7 ≤ p → p % 4 = 1 → 0 < u → u < v → 5 ≤ w →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime v → p ∣ u ^ 2 + v ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ b ∧
      u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p ∧
      (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * p ^ p * a ^ p * b ^ p ∧
      w = p * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

def H2 : Prop :=
  ∀ p u v w : ℕ, 300 < p → p.Prime → 7 ≤ p → p % 4 = 1 → 0 < u → u < v → 5 ≤ w →
    u % 2 = 1 → v % 2 = 1 → w % 4 = 1 → u.Coprime v → p ∣ u ^ 2 + v ^ 2 →
    (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ b ∧
      u ^ 2 + v ^ 2 = 2 * p ^ (p - 1) * a ^ p ∧
      (u ^ 2) ^ p + (v ^ 2) ^ p = 2 * p ^ p * a ^ p * b ^ p ∧
      w = p * a * b ∧ ∀ q : ℕ, q.Prime → q ∣ b → 4 * p ∣ q - 1) →
    (u ^ 2) ^ p + (v ^ 2) ^ p ≠ 2 * w ^ p

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 p u v w
  by_cases h : p ≤ 300
  · exact h1 p u v w h
  · exact h2 p u v w (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1
