import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ a t b : ℕ, a ≤ 300 → 0 < t → 0 < b → 3 * t ^ 2 < a → 49 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 24 = 1 → t % 2 = 0 → b % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 243 * t ^ 10 ≠ a ^ 5

def H2 : Prop :=
  ∀ a t b : ℕ, 300 < a → 0 < t → 0 < b → 3 * t ^ 2 < a → 49 ≤ a →
    a.Coprime t → b.Coprime t → a.Coprime b → ¬ 3 ∣ b →
    a % 24 = 1 → t % 2 = 0 → b % 2 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ a → p % 6 = 1) →
    b ^ 2 + 243 * t ^ 10 ≠ a ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 a t b
  by_cases h : a ≤ 300
  · exact h1 a t b h
  · exact h2 a t b (Nat.lt_of_not_ge h)

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
