import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2

/-!
Split H2 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ a b k s t : ℕ, a ≤ 300 → 0 < a → 0 < b → a.Coprime b → k.Prime → 197 ≤ k →
    ¬ k ∣ a + b → ¬ k ∣ a → ¬ k ∣ b →
    ¬ (2 * k + 1).Prime → ¬ (4 * k + 1).Prime → ¬ (8 * k + 1).Prime →
    ¬ (10 * k + 1).Prime → ¬ (14 * k + 1).Prime → ¬ (16 * k + 1).Prime →
    2 ≤ s → 2 * k + 1 ≤ t → Odd t → t % (2 * k) = 1 →
    a.Coprime s → b.Coprime s → s.Coprime t → ¬ k ∣ s → ¬ k ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = s ^ k → (a ^ k + b ^ k) / (a + b) ≠ t ^ k

def H2 : Prop :=
  ∀ a b k s t : ℕ, 300 < a → 0 < a → 0 < b → a.Coprime b → k.Prime → 197 ≤ k →
    ¬ k ∣ a + b → ¬ k ∣ a → ¬ k ∣ b →
    ¬ (2 * k + 1).Prime → ¬ (4 * k + 1).Prime → ¬ (8 * k + 1).Prime →
    ¬ (10 * k + 1).Prime → ¬ (14 * k + 1).Prime → ¬ (16 * k + 1).Prime →
    2 ≤ s → 2 * k + 1 ≤ t → Odd t → t % (2 * k) = 1 →
    a.Coprime s → b.Coprime s → s.Coprime t → ¬ k ∣ s → ¬ k ∣ t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * k ∣ q - 1) →
    t < s ^ (k - 1) → (s ^ (k - 1)) ^ k ≤ 2 ^ (k - 1) * t ^ k →
    ((Odd a ∧ Odd b ∧ Even s ∧ 2 ^ k ∣ a + b ∧ 2048 ∣ a + b) ∨
     (Odd s ∧ ((Even a ∧ Odd b) ∨ (Odd a ∧ Even b)))) →
    a + b = s ^ k → (a ^ k + b ^ k) / (a + b) ≠ t ^ k

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 a b k s t
  by_cases h : a ≤ 300
  · exact h1 a b k s t h
  · exact h2 a b k s t (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H2_R1
