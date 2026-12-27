import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ p v s t : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ s ^ 3) ∨
     (Odd s ∧ ((Even (v + s ^ 3) ∧ Odd v) ∨ (Odd (v + s ^ 3) ∧ Even v)))) →
    (v + s ^ 3) ^ p ≠ v ^ p + (s * t) ^ 3

def H2 : Prop :=
  ∀ p v s t : ℕ, 300 < p → p.Prime → 5 ≤ p → 0 < v → 0 < s → 2 * p + 1 ≤ t →
    Odd t → t % (2 * p) = 1 → v.Coprime s → s.Coprime t → v.Coprime t →
    ¬ p ∣ s → ¬ p ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    ((Odd (v + s ^ 3) ∧ Odd v ∧ Even s ∧ 8 ∣ s ^ 3) ∨
     (Odd s ∧ ((Even (v + s ^ 3) ∧ Odd v) ∨ (Odd (v + s ^ 3) ∧ Even v)))) →
    (v + s ^ 3) ^ p ≠ v ^ p + (s * t) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 p v s t
  by_cases h : p ≤ 300
  · exact h1 p v s t h
  · exact h2 p v s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H1_R1_H3_R1_H3_R1
