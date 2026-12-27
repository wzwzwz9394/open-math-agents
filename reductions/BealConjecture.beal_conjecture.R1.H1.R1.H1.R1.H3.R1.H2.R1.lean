import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p u v w s t : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    p ∣ u + v → ¬ p ∣ u → ¬ p ∣ v → 0 < s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ 3 < (p ^ 2 * s ^ 3) ^ (p - 1) →
    (p ^ 2 * s ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ 3) →
    ((Odd u ∧ Odd v ∧ Even s ∧ 8 ∣ u + v) ∨
     (Odd s ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = p ^ 2 * s ^ 3 → w = p * s * t → (u ^ p + v ^ p) / (u + v) ≠ p * t ^ 3

def H2 : Prop :=
  ∀ p u v w s t : ℕ, 300 < p → p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    p ∣ u + v → ¬ p ∣ u → ¬ p ∣ v → 0 < s → 2 * p + 1 ≤ t → Odd t → t % (2 * p) = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p * t ^ 3 < (p ^ 2 * s ^ 3) ^ (p - 1) →
    (p ^ 2 * s ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * t ^ 3) →
    ((Odd u ∧ Odd v ∧ Even s ∧ 8 ∣ u + v) ∨
     (Odd s ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = p ^ 2 * s ^ 3 → w = p * s * t → (u ^ p + v ^ p) / (u + v) ≠ p * t ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 p u v w s t
  by_cases h : p ≤ 300
  · exact h1 p u v w s t h
  · exact h2 p u v w s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H2_R1
