import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ u v s t : ℕ, u ≤ 300 → 0 < v → v < u → u.Coprime v →
    4 ≤ s → 1051 ≤ t → Odd t → t % 14 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 3 ∣ s → ¬ 7 ∣ s → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → s ^ 18 ≤ 64 * t ^ 3 →
    u + v = s ^ 3 →
    4 * (t : ℤ) ^ 3 =
      ((s : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (Even s → t % 56 = 15) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ 3

def H2 : Prop :=
  ∀ u v s t : ℕ, 300 < u → 0 < v → v < u → u.Coprime v →
    4 ≤ s → 1051 ≤ t → Odd t → t % 14 = 1 →
    s.Coprime t → u.Coprime s → v.Coprime s → ¬ 3 ∣ s → ¬ 7 ∣ s → ¬ 7 ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 14 ∣ q - 1) →
    t < s ^ 6 → s ^ 18 ≤ 64 * t ^ 3 →
    u + v = s ^ 3 →
    4 * (t : ℤ) ^ 3 =
      ((s : ℤ) ^ 3 * (2 * (u : ℤ) ^ 2 - 3 * (u : ℤ) * (v : ℤ) + 2 * (v : ℤ) ^ 2)) ^ 2 +
      7 * ((u : ℤ) * (v : ℤ) * ((u : ℤ) - (v : ℤ))) ^ 2 →
    (Even s → t % 56 = 15) →
    (u ^ 7 + v ^ 7) / (u + v) ≠ t ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 u v s t
  by_cases h : u ≤ 300
  · exact h1 u v s t h
  · exact h2 u v s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H1_R1_H2_R1
